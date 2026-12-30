/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Inverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Singular

/-!
# Exact first-passage masses for each time, landing and word
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Exact congruence and inequalities on an endpoint and a reversed itinerary. -/
def inverseCell (X Y : ℝ) (n y : ℕ) (J : ℕ → Fin F.p) : Prop :=
  (y : ℝ) ≤ Y ∧
  AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J) =
    Submodule.Quotient.mk (y : ℤ) ∧
  (F.q : ℝ)^F.expSum n J * X ≤ F.inverseNumerator n J y ∧
  (F.inverseNumerator n J y : ℝ) < (F.q : ℝ)^F.expSum n J * (2*X) ∧
  ∀ i, 1 ≤ i → i < n → (F.q : ℝ)^F.expSum i J * Y < F.inverseNumerator i J y

/-- Read the first n residues of x in the order used for offsets. -/
def reverseCode (n x : ℕ) : Fin n → Fin F.p :=
  fun j => F.res (F.T^[n-1-j.val] x)

theorem reverseCode_eq_iff (n x : ℕ) (w : Fin n → Fin F.p) :
    F.reverseCode n x = w ↔ ∀ i < n, F.res (F.T^[i] x) = F.extendWord w (n-1-i) := by
  constructor
  · rintro rfl i hi
    simp [extendWord,reverseCode,show n-1-i < n by omega,show n-1-(n-1-i) = i by omega]
  · intro h
    funext j
    have hj := j.isLt
    simpa [reverseCode,extendWord,show n-1-(n-1-j.val) = j.val by omega] using
      h (n-1-j.val) (by omega)

/-- The real inequalities that force positivity when the congruence is solved. -/
theorem inverse_interval (hF : F.Admissible) {n : ℕ} {J : ℕ → Fin F.p} {y x : ℤ}
    (he : F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * x) (X : ℝ) :
    ((F.q : ℝ)^F.expSum n J * X ≤ F.inverseNumerator n J y ∧
      (F.inverseNumerator n J y : ℝ) < (F.q : ℝ)^F.expSum n J * (2*X)) ↔
      X ≤ x ∧ (x : ℝ) < 2*X := by
  have hq : (0 : ℝ) < F.q := by exact_mod_cast (by have := hF.two_le_q; omega : 0 < F.q)
  rw [he]
  push_cast
  rw [mul_le_mul_iff_right₀ (by positivity),mul_lt_mul_iff_right₀ (by positivity)]

/-- A solution of the terminal congruence in the source interval gives an actual first hit. -/
theorem inverseCell_iff (hF : F.Admissible) {X Y : ℝ} (hX : 0 < X) (hY : Y < X)
    (n y : ℕ) (w : Fin n → Fin F.p) :
    F.inverseCell X Y n y (F.extendWord w) ↔
      ∃ x ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, F.tau Y x = n ∧ F.hit Y x = .height y ∧
        F.reverseCode n x = w := by
  let J := F.extendWord w
  constructor
  · rintro ⟨hy,hcong,h₁,h₂,hgt⟩
    obtain ⟨x,he⟩ := (F.inverse_integral hF n J y).mpr hcong
    have hs := (F.inverse_interval hF he X).mp ⟨h₁,h₂⟩
    have hx : 0 < x := by exact_mod_cast hX.trans_le hs.1
    lift x to ℕ using hx.le
    push_cast at hs
    have hx' : 0 < x := by omega
    refine ⟨x,mem_Ico.mpr ⟨Nat.ceil_le.mpr hs.1,Nat.lt_ceil.mpr hs.2⟩,?_⟩
    rw [F.reverseCode_eq_iff]
    exact (F.inverse_passage hF n J y hx' (hY.trans_le hs.1)).mpr ⟨hy,he,hgt⟩
  · rintro ⟨x,hx,ht,hh,hw⟩
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil] at hx
    have hx' : 0 < x := by exact_mod_cast hX.trans_le hx.1
    obtain ⟨hy,he,hgt⟩ := (F.inverse_passage hF n J y hx' (hY.trans_le hx.1)).mp
      ⟨ht,hh,(F.reverseCode_eq_iff n x w).mp hw⟩
    have hs := (F.inverse_interval hF he X).mpr (by push_cast; exact hx)
    exact ⟨hy,(F.inverse_integral hF n J y).mp ⟨_,he⟩,hs.1,hs.2,hgt⟩

/-- No two positive sources give the same passage time, landing and word. -/
theorem reverseCode_injective_at_hit (hF : F.Admissible) {Y : ℝ} {n y x z : ℕ}
    {w : Fin n → Fin F.p} (hx : 0 < x) (hz : 0 < z)
    (hx' : F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w)
    (hz' : F.tau Y z = n ∧ F.hit Y z = .height y ∧ F.reverseCode n z = w) : x = z := by
  have he (a : ℕ) (ha : 0 < a)
      (h : F.tau Y a = n ∧ F.hit Y a = .height y ∧ F.reverseCode n a = w) :
      F.inverseNumerator n (F.extendWord w) y = (F.q : ℤ)^F.expSum n (F.extendWord w) * a := by
    have hh := (F.hit_eq_some h.1).symm.trans h.2.1
    exact (F.inverse_orbit hF n _ y ha).mpr
      ⟨by rw [Height.height.inj hh],(F.reverseCode_eq_iff n a w).mp h.2.2⟩
  have hq : (0 : ℤ) < F.q := by have := hF.two_le_q; omega
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ hq.ne') ((he x hx hx').symm.trans (he z hz hz'))

open scoped Classical in
/-- Exact single-cell mass before the normalization change in Lemma 13. -/
theorem inverse_cell_mass (hF : F.Admissible) {X Y : ℝ} (hX : 0 < X) (hY : Y < X)
    (n y : ℕ) (w : Fin n → Fin F.p) :
    (shell X).real {x | F.tau Y x = n ∧ F.hit Y x = .height y ∧ F.reverseCode n x = w} =
      (if F.inverseCell X Y n y (F.extendWord w) then (1 : ℝ) else 0) /
        (Ico ⌈X⌉₊ ⌈2*X⌉₊).card := by
  rw [shell_real_eq]
  congr 1
  split
  · rename_i hc
    obtain ⟨x,hx,he⟩ := (F.inverseCell_iff hF hX hY n y w).mp hc
    have hp (a : ℕ) (ha : a ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊) : 0 < a := by
      exact_mod_cast hX.trans_le (Nat.ceil_le.mp (mem_Ico.mp ha).1)
    rw [Nat.cast_eq_one,card_eq_one]
    refine ⟨x,?_⟩
    ext z
    rw [mem_filter,mem_singleton]
    exact ⟨fun hz => F.reverseCode_injective_at_hit hF (hp z hz.1) (hp x hx) hz.2 he,
      by rintro rfl; exact ⟨hx,he⟩⟩
  · rename_i hc
    rw [Nat.cast_eq_zero,card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      hc ((F.inverseCell_iff hF hX hY n y w).mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
