/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.DigitSplit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Coding

/-!
# Integer inverse branches and reversed itineraries in Lemma 13
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Numerator of the predecessor after the first n reversed letters, over q^S_n. -/
def inverseNumerator (n : ℕ) (J : ℕ → Fin F.p) (y : ℤ) : ℤ :=
  (F.p : ℤ)^n * y - F.realP n J

theorem inverseNumerator_succ (n : ℕ) (J : ℕ → Fin F.p) (y : ℤ) :
    (F.p : ℤ) * F.inverseNumerator n J y =
      F.inverseNumerator (n+1) J y + (F.q : ℤ)^F.expSum n J * F.r (J n) := by
  rw [inverseNumerator, inverseNumerator, F.realP_succ, pow_succ]
  ring

/-- The terminal integrality test in Lemma 13, before the sign check. -/
theorem inverse_integral (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) (y : ℤ) :
    (F.q : ℤ)^F.expSum n J ∣ F.inverseNumerator n J y ↔
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J) =
        Submodule.Quotient.mk y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J))
    rw [← hz, mk_eq_mk_iff]
    have hc : IsCoprime ((F.q : ℤ)^F.expSum n J) ((F.p : ℤ)^n) :=
      (Nat.isCoprime_iff_coprime.mpr hF.coprime.symm).pow
    apply hc.dvd_of_dvd_mul_left
    have hd := dvd_neg.mpr (dvd_add h (F.dvd_realP_sub hF hz.symm))
    unfold inverseNumerator at hd
    convert hd using 1
    ring
  · intro h
    simpa [inverseNumerator] using dvd_neg.mpr (F.dvd_realP_sub hF h)

/-- Propagate integrality backwards without any positivity assumption. -/
theorem inverse_step_int (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) (y x : ℤ)
    (hx : F.inverseNumerator (n+1) J y = (F.q : ℤ)^F.expSum (n+1) J * x) :
    ∃ z : ℤ, F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * z ∧
      (F.p : ℤ) * z = (F.q : ℤ)^F.d (J n) * x + F.r (J n) := by
  have he := F.inverseNumerator_succ n J y
  rw [hx, F.expSum_succ, pow_add, mul_assoc, ← mul_add] at he
  have hc : IsCoprime ((F.q : ℤ)^F.expSum n J) (F.p : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hF.coprime.symm).pow_left
  obtain ⟨z,hz⟩ := hc.dvd_of_dvd_mul_left (show (F.q : ℤ)^F.expSum n J ∣
    (F.p : ℤ) * F.inverseNumerator n J y from ⟨_, he⟩)
  refine ⟨z,hz,?_⟩
  rw [hz, mul_left_comm] at he
  have hq : (0 : ℤ) < F.q := by have := hF.two_le_q; omega
  exact mul_left_cancel₀ (pow_ne_zero _ hq.ne') he

/-- The forced residue at a positive predecessor identifies its branch. -/
theorem inverse_step (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) (y : ℤ)
    {x : ℕ} (hx : 0 < x) :
    F.inverseNumerator (n+1) J y = (F.q : ℤ)^F.expSum (n+1) J * x ↔
      F.res x = J n ∧ F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * F.T x := by
  have hp : (0 : ℤ) < F.p := by have := F.hp; omega
  have ht := (F.T_spec hF x hx).1
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := F.inverse_step_int hF n J y x h
    have hc : IsCoprime (F.p : ℤ) ((F.q : ℤ)^F.d (J n)) :=
      (Nat.isCoprime_iff_coprime.mpr hF.coprime).pow_right
    have hd : (F.p : ℤ) ∣ (F.q : ℤ)^F.d (J n) * (J n).val + F.r (J n) := by
      simpa using Int.ModEq.dvd (hF.cong (J n)).symm
    have hs : (F.p : ℤ) ∣ (x : ℤ) - (J n).val := by
      apply hc.dvd_of_dvd_mul_left
      convert dvd_sub (dvd_mul_right (F.p : ℤ) z) hd using 1
      rw [he]; ring
    have hr : F.res x = J n := by
      apply Fin.ext
      change x % F.p = _
      have hm : (J n).val ≡ x [MOD F.p] := Nat.modEq_iff_dvd.mpr hs
      exact Eq.trans (show x % F.p = (J n).val % F.p from hm.symm) (Nat.mod_eq_of_lt (J n).isLt)
    rw [hr] at ht
    rw [mul_left_cancel₀ hp.ne' (he.trans ht.symm)] at hz
    exact ⟨hr,hz⟩
  · rintro ⟨hr,h⟩
    rw [hr] at ht
    have he := F.inverseNumerator_succ n J y
    rw [h] at he
    rw [F.expSum_succ, pow_add]
    linear_combination -he + (F.q : ℤ)^F.expSum n J * ht

/-- Exact coding with the endpoint included. -/
theorem inverse_orbit (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) (y : ℤ)
    {x : ℕ} (hx : 0 < x) :
    F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * x ↔
      ((F.T^[n] x : ℕ) : ℤ) = y ∧ ∀ i < n, F.res (F.T^[i] x) = J (n-1-i) := by
  induction n generalizing x with
  | zero => simp [inverseNumerator,realP,expSum,eq_comm]
  | succ n ih =>
    rw [F.inverse_step hF n J y hx, ih (T_pos hF hx), Function.iterate_succ_apply]
    constructor
    · rintro ⟨hr,he,hw⟩
      refine ⟨he,fun i hi => ?_⟩
      cases i with
      | zero => simpa using hr
      | succ i =>
        rw [Function.iterate_succ_apply, show n+1-1-(i+1) = n-1-i by omega]
        exact hw i (by omega)
    · rintro ⟨he,hw⟩
      refine ⟨by simpa using hw 0 (by omega),he,fun i hi => ?_⟩
      rw [← Function.iterate_succ_apply, show n-1-i = n+1-1-(i+1) by omega]
      exact hw (i+1) (by omega)

/-- Recover the intermediate heights without dividing in the integers. -/
theorem inverse_prefix (hF : F.Admissible) {n : ℕ} {J : ℕ → Fin F.p} {y : ℤ}
    {x : ℕ} (hx : 0 < x)
    (he : F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * x)
    {i : ℕ} (hi : i ≤ n) :
    F.inverseNumerator i J y = (F.q : ℤ)^F.expSum i J * F.T^[n-i] x := by
  induction n generalizing x with
  | zero => simpa [Nat.eq_zero_of_le_zero hi] using he
  | succ n ih =>
    by_cases h : i = n+1
    · simpa [h] using he
    rw [show n+1-i = n-i+1 by omega, Function.iterate_succ_apply]
    exact ih (T_pos hF hx) ((F.inverse_step hF n J y hx).mp he).2 (by omega)

/-- The first-passage inequalities in reversed order. The source check is separate. -/
theorem inverse_passage (hF : F.Admissible) (n : ℕ) (J : ℕ → Fin F.p) (y : ℕ)
    {x : ℕ} (hx : 0 < x) {Y : ℝ} (hY : Y < x) :
    (F.tau Y x = n ∧ F.hit Y x = .height y ∧
      ∀ i < n, F.res (F.T^[i] x) = J (n-1-i)) ↔
    (y : ℝ) ≤ Y ∧ F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * x ∧
      ∀ i, 1 ≤ i → i < n → (F.q : ℝ)^F.expSum i J * Y < F.inverseNumerator i J y := by
  classical
  have hq : (0 : ℝ) < F.q := by exact_mod_cast (by have := hF.two_le_q; omega : 0 < F.q)
  have hm (he : F.inverseNumerator n J y = (F.q : ℤ)^F.expSum n J * x)
      {i : ℕ} (hi : i ≤ n) :
      (F.q : ℝ)^F.expSum i J * Y < F.inverseNumerator i J y ↔
        Y < ((F.T^[n-i] x : ℕ) : ℝ) := by
    rw [F.inverse_prefix hF hx he hi]
    push_cast
    exact mul_lt_mul_iff_right₀ (by positivity)
  constructor
  · rintro ⟨ht,hh,hw⟩
    rw [F.hit_eq_some ht] at hh
    have hy := Height.height.inj hh
    have he := (F.inverse_orbit hF n J y hx).mpr ⟨by rw [hy],hw⟩
    have ha : ∃ a : ℕ, ((F.T^[a] x : ℕ) : ℝ) ≤ Y := by
      by_contra! hn
      rw [F.tau_eq_top hn] at ht
      simp at ht
    have hf := F.tau_eq_coe (Nat.find_spec ha)
      (fun _ hi => lt_of_not_ge (Nat.find_min ha hi))
    have heq : n = Nat.find ha := by exact_mod_cast ht.symm.trans hf
    refine ⟨?_,he,fun i h1 hi => (hm he hi.le).mpr ?_⟩
    · rw [← hy,heq]
      exact Nat.find_spec ha
    · exact lt_of_not_ge (Nat.find_min ha (by omega))
  · rintro ⟨hy,he,hgt⟩
    obtain ⟨hy',hw⟩ := (F.inverse_orbit hF n J y hx).mp he
    have heq : F.T^[n] x = y := by exact_mod_cast hy'
    have ht : F.tau Y x = n := by
      apply F.tau_eq_coe
      · rwa [heq]
      intro a ha
      by_cases h : a = 0
      · simpa [h] using hY
      have hi := (hm he (Nat.sub_le n a)).mp (hgt (n-a) (by omega) (by omega))
      rwa [show n-(n-a) = a by omega] at hi
    exact ⟨ht,by rw [F.hit_eq_some ht,heq],hw⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
