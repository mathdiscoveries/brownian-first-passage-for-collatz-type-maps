/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Elementary

/-!
# Coding of itineraries (Lemma 1(a) of the written proof)

* `Table.itinerary n x`: the itinerary `(x mod p, T(x) mod p, …, T^{n-1}(x) mod p)`.
For an admissible table `F`:
* `Table.itinerary_congr`, `Table.dvd_of_itinerary_eq`: on positive integers the itinerary of
  length `n` depends exactly on the residue mod `p^n`.
* `Table.card_itinerary_Ico`: every block of `p^n` consecutive positive integers contains
  exactly one integer of each itinerary.
* `Table.shell_itinerary`, `Table.tvSup_shell_itinerary`: for `X ≥ 2` and a uniform `N` in
  `[X, 2X)`, each itinerary has probability within `2/X` of `p^{-n}`, and the itinerary law is
  within total variation `2 p^n / X` of the uniform law.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory

namespace Table

variable (F : Table)

/-- The itinerary of length `n` of `x`: `i ↦ T^i(x) mod p`. -/
def itinerary (n x : ℕ) : Fin n → Fin F.p := fun i => F.res (F.T^[i] x)

variable {F}

/-- The itinerary of length `n + 1` is the residue of `x` followed by the itinerary of
`T(x)`. -/
theorem itinerary_succ (n x : ℕ) :
    F.itinerary (n + 1) x = Fin.cons (F.res x) (F.itinerary n (F.T x)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [itinerary]
  · simp only [itinerary, Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]

/-- `T` maps positive integers to positive integers. -/
theorem T_pos (hF : F.Admissible) {x : ℕ} (hx : 0 < x) : 0 < F.T x :=
  (F.T_spec hF x hx).2

/-- All iterates of a positive integer are positive. -/
theorem iterate_T_pos (hF : F.Admissible) {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < F.T^[i] x := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact T_pos hF ih

/-- The exact identity `p T(x) = q^{d_j} x + r_j` for `x > 0`, `j = x mod p`. -/
theorem p_mul_T (hF : F.Admissible) {x : ℕ} (hx : 0 < x) :
    (F.p : ℤ) * (F.T x : ℤ) = (F.q : ℤ) ^ F.d (F.res x) * (x : ℤ) + F.r (F.res x) :=
  (F.T_spec hF x hx).1

/-- Two positive integers with the same residue mod `p`: `p (T x − T y) = q^{d_j} (x − y)`. -/
theorem p_mul_T_sub (hF : F.Admissible) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hr : F.res x = F.res y) :
    (F.p : ℤ) * ((F.T x : ℤ) - F.T y) = (F.q : ℤ) ^ F.d (F.res x) * ((x : ℤ) - y) := by
  have h1 := p_mul_T hF hx
  have h2 := p_mul_T hF hy
  rw [hr] at h1 ⊢
  linear_combination h1 - h2

/-- Natural numbers that agree mod `p` have the same residue. -/
theorem res_eq_of_dvd {x y : ℕ} (h : (F.p : ℤ) ∣ (x : ℤ) - y) : F.res x = F.res y := by
  have h' : y ≡ x [MOD F.p] := Nat.modEq_iff_dvd.mpr h
  exact Fin.ext h'.symm

/-- Natural numbers with the same residue agree mod `p`. -/
theorem dvd_of_res_eq {x y : ℕ} (h : F.res x = F.res y) : (F.p : ℤ) ∣ (x : ℤ) - y := by
  have h' : x ≡ y [MOD F.p] := congrArg Fin.val h
  exact Nat.modEq_iff_dvd.mp h'.symm

/-- `p > 0` as an integer. -/
theorem p_pos_int : (0 : ℤ) < F.p := by have := F.hp; omega

/-- The itinerary of length `n` of a positive integer depends only on its residue mod `p^n`. -/
theorem itinerary_congr (hF : F.Admissible) (n : ℕ) :
    ∀ x y : ℕ, 0 < x → 0 < y → (F.p : ℤ) ^ n ∣ (x : ℤ) - y →
      F.itinerary n x = F.itinerary n y := by
  induction n with
  | zero => intro x y _ _ _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y hx hy h
    have hr : F.res x = F.res y :=
      res_eq_of_dvd ((dvd_pow_self (F.p : ℤ) (Nat.succ_ne_zero n)).trans h)
    rw [itinerary_succ, itinerary_succ, hr]
    congr 1
    apply ih _ _ (T_pos hF hx) (T_pos hF hy)
    obtain ⟨t, ht⟩ := h
    have hs := p_mul_T_sub hF hx hy hr
    rw [ht] at hs
    have hT : (F.T x : ℤ) - F.T y = (F.p : ℤ) ^ n * ((F.q : ℤ) ^ F.d (F.res x) * t) := by
      apply mul_left_cancel₀ (p_pos_int (F := F)).ne'
      rw [hs]; ring
    exact ⟨_, hT⟩

/-- The `Nat.ModEq` form of `itinerary_congr`. -/
theorem itinerary_congr_modEq (hF : F.Admissible) {n x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≡ y [MOD F.p ^ n]) : F.itinerary n x = F.itinerary n y := by
  apply itinerary_congr hF n x y hx hy
  have := Nat.modEq_iff_dvd.mp h.symm
  exact_mod_cast this

/-- Conversely, positive integers with the same itinerary of length `n` agree mod `p^n`. -/
theorem dvd_of_itinerary_eq (hF : F.Admissible) (n : ℕ) :
    ∀ x y : ℕ, 0 < x → 0 < y → F.itinerary n x = F.itinerary n y →
      (F.p : ℤ) ^ n ∣ (x : ℤ) - y := by
  induction n with
  | zero => intro x y _ _ _; simp
  | succ n ih =>
    intro x y hx hy h
    rw [itinerary_succ, itinerary_succ] at h
    obtain ⟨hr, hit⟩ := Fin.cons_inj.mp h
    have hT := ih _ _ (T_pos hF hx) (T_pos hF hy) hit
    obtain ⟨s, hs⟩ := dvd_of_res_eq hr
    have h1 := p_mul_T_sub hF hx hy hr
    rw [hs] at h1
    have h2 : (F.T x : ℤ) - F.T y = (F.q : ℤ) ^ F.d (F.res x) * s := by
      apply mul_left_cancel₀ (p_pos_int (F := F)).ne'
      rw [h1]; ring
    rw [h2] at hT
    have hcop : IsCoprime ((F.p : ℤ) ^ n) ((F.q : ℤ) ^ F.d (F.res x)) :=
      (Nat.isCoprime_iff_coprime.mpr hF.coprime).pow
    have h3 : (F.p : ℤ) ^ n ∣ s := hcop.dvd_of_dvd_mul_left hT
    rw [hs, pow_succ, mul_comm ((F.p : ℤ) ^ n)]
    exact mul_dvd_mul_left _ h3

/-- Every block `[a, a + p^n)` of positive integers contains exactly one integer of each
itinerary of length `n` (Lemma 1(a), the coding bijection). -/
theorem card_itinerary_Ico (hF : F.Admissible) (n a : ℕ) (ha : 1 ≤ a) (w : Fin n → Fin F.p) :
    ((Finset.Ico a (a + F.p ^ n)).filter (fun x => F.itinerary n x = w)).card = 1 := by
  set s := Finset.Ico a (a + F.p ^ n) with hs
  have hinj : Set.InjOn (F.itinerary n) (s : Set ℕ) := by
    intro x hx y hy hxy
    simp only [hs, Finset.coe_Ico, Set.mem_Ico] at hx hy
    have hd := dvd_of_itinerary_eq hF n x y (by omega) (by omega) hxy
    have hP : (0 : ℤ) < (F.p : ℤ) ^ n := pow_pos (p_pos_int (F := F)) n
    have hx' : (x : ℤ) < a + (F.p : ℤ) ^ n := by exact_mod_cast hx.2
    have hy' : (y : ℤ) < a + (F.p : ℤ) ^ n := by exact_mod_cast hy.2
    have hxa : (a : ℤ) ≤ x := by exact_mod_cast hx.1
    have hya : (a : ℤ) ≤ y := by exact_mod_cast hy.1
    have hab : |(x : ℤ) - y| < (F.p : ℤ) ^ n := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hd hab
    omega
  have hsurj : Set.SurjOn (F.itinerary n) (s : Set ℕ)
      ((Finset.univ : Finset (Fin n → Fin F.p)) : Set _) := by
    apply Finset.surjOn_of_injOn_of_card_le _ (fun _ _ => Finset.mem_coe.mpr
      (Finset.mem_univ _)) hinj
    simp [hs]
  obtain ⟨x₀, hx₀, hw⟩ := hsurj (Finset.mem_coe.mpr (Finset.mem_univ w))
  rw [Finset.card_eq_one]
  refine ⟨x₀, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hyw⟩
    exact hinj (Finset.mem_coe.mpr hy) hx₀ (hyw.trans hw.symm)
  · rintro rfl
    exact ⟨Finset.mem_coe.mp hx₀, hw⟩

/-- `Q` consecutive blocks of length `p^n` contain exactly `Q` integers of each itinerary. -/
theorem card_itinerary_Ico_mul (hF : F.Admissible) (n a : ℕ) (ha : 1 ≤ a)
    (w : Fin n → Fin F.p) (Q : ℕ) :
    ((Finset.Ico a (a + Q * F.p ^ n)).filter (fun x => F.itinerary n x = w)).card = Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have h1 : a ≤ a + Q * F.p ^ n := Nat.le_add_right _ _
    have h2 : a + Q * F.p ^ n ≤ a + (Q + 1) * F.p ^ n := by
      have : (Q + 1) * F.p ^ n = Q * F.p ^ n + F.p ^ n := by ring
      omega
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih]
    have h3 : a + (Q + 1) * F.p ^ n = (a + Q * F.p ^ n) + F.p ^ n := by ring
    rw [h3, card_itinerary_Ico hF n _ (by omega) w]

/-- Among the `M` consecutive integers `[a, a + M)` (`a ≥ 1`) the number `c` of integers of a
given itinerary of length `n` satisfies `|c / M − p^{-n}| ≤ 1 / M`. -/
theorem abs_card_itinerary_div_sub_le (hF : F.Admissible) (n a M : ℕ) (ha : 1 ≤ a)
    (hM : 0 < M) (w : Fin n → Fin F.p) :
    |(((Finset.Ico a (a + M)).filter (fun x => F.itinerary n x = w)).card : ℝ) / M -
      ((F.p : ℝ) ^ n)⁻¹| ≤ 1 / M := by
  set P := F.p ^ n with hP
  have hP0 : 0 < P := pow_pos (by have := F.hp; omega) n
  set Q := M / P with hQ
  have hdm : P * Q + M % P = M := Nat.div_add_mod M P
  have hmod := Nat.mod_lt M hP0
  set c := ((Finset.Ico a (a + M)).filter (fun x => F.itinerary n x = w)).card
  have hlo : Q ≤ c := by
    rw [← card_itinerary_Ico_mul hF n a ha w Q]
    apply Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right _))
    have : Q * P ≤ M := by rw [mul_comm]; exact Nat.mul_div_le M P
    show a + Q * P ≤ a + M
    omega
  have hhi : c ≤ Q + 1 := by
    rw [← card_itinerary_Ico_mul hF n a ha w (Q + 1)]
    apply Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right _))
    have : (Q + 1) * P = P * Q + P := by ring
    show a + M ≤ a + (Q + 1) * P
    omega
  have hMr : (M : ℝ) = P * Q + (M % P : ℕ) := by exact_mod_cast hdm.symm
  have hmr : ((M % P : ℕ) : ℝ) < P := by exact_mod_cast hmod
  have hmr0 : (0 : ℝ) ≤ ((M % P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcl : (Q : ℝ) ≤ c := by exact_mod_cast hlo
  have hch : (c : ℝ) ≤ Q + 1 := by exact_mod_cast hhi
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hPcast : ((F.p : ℝ) ^ n) = (P : ℝ) := by rw [hP]; push_cast; rfl
  rw [hPcast]
  have key : |(c : ℝ) * P - M| ≤ P := by
    rw [abs_le]; constructor <;> nlinarith
  have heq : (c : ℝ) / M - (P : ℝ)⁻¹ = ((c : ℝ) * P - M) / (M * P) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hMpos hPr), div_le_div_iff₀ (mul_pos hMpos hPr) hMpos]
  nlinarith

/-- The shell set is the integer interval `[⌈X⌉, ⌈2X⌉)`. -/
theorem shellSet_eq_Ico (X : ℝ) :
    {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X} = ((Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ : Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
  rw [Nat.ceil_le, Nat.lt_ceil]

/-- The shell gives each subset the proportion of the shell set it contains. -/
theorem shell_real_eq (X : ℝ) (t : Set ℕ) [DecidablePred (· ∈ t)] :
    (shell X).real t = (((Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊).filter (· ∈ t)).card : ℝ) /
      (Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊).card := by
  have hst : ((Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊ : Finset ℕ) : Set ℕ) ∩ t =
      (((Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊).filter (· ∈ t) : Finset ℕ) : Set ℕ) := by
    ext x; simp
  rw [Measure.real, shell, uniformOn, shellSet_eq_Ico,
    cond_apply (Finset.measurableSet _), hst, Measure.count_apply_finset,
    Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Lemma 1(a): for `X ≥ 2` and a uniform `N` in `[X, 2X)`, every itinerary of length `n` has
probability within `2 / X` of `p^{-n}`. -/
theorem shell_itinerary (hF : F.Admissible) (n : ℕ) {X : ℝ} (hX : 2 ≤ X)
    (w : Fin n → Fin F.p) :
    |(shell X).real {x | F.itinerary n x = w} - ((F.p : ℝ) ^ n)⁻¹| ≤ 2 / X := by
  classical
  rw [shell_real_eq]
  set a := ⌈X⌉₊
  set b := ⌈2 * X⌉₊
  have hXa : X ≤ a := Nat.le_ceil X
  have haX : (a : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hbX : 2 * X ≤ b := Nat.le_ceil _
  have ha : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hMr : X / 2 ≤ ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab]; linarith
  have hM : 0 < b - a := by
    have : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hb : b = a + (b - a) := by omega
  have h := abs_card_itinerary_div_sub_le hF n a (b - a) ha hM w
  rw [← hb] at h
  simp only [Set.mem_ofPred_eq, Nat.card_Ico]
  refine h.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Lemma 1(a) in total variation: for `X ≥ 2` the law of the itinerary of length `n` of a
uniform `N` in `[X, 2X)` is within `2 p^n / X` of the uniform law on words. -/
theorem tvSup_shell_itinerary (hF : F.Admissible) (n : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    tvSup ((shell X).map (F.itinerary n)) (uniformOn Set.univ) ≤ 2 * (F.p : ℝ) ^ n / X := by
  classical
  have := isProbabilityMeasure_shell (by linarith : (1 : ℝ) ≤ X)
  have : Nonempty {s : Set (Fin n → Fin F.p) // MeasurableSet s} :=
    ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply ciSup_le
  rintro ⟨s, -⟩
  have hmeas : Measurable (F.itinerary n) := measurable_from_nat
  have h1 : ((shell X).map (F.itinerary n)).real s =
      ∑ w ∈ s.toFinset, (shell X).real {x | F.itinerary n x = w} := by
    rw [map_measureReal_apply hmeas MeasurableSet.of_discrete]
    conv_lhs => rw [← Set.coe_toFinset s]
    rw [← sum_measureReal_preimage_singleton _ (fun _ _ => MeasurableSet.of_discrete)]
    rfl
  have h2 : (uniformOn (Set.univ : Set (Fin n → Fin F.p))).real s =
      ∑ w ∈ s.toFinset, ((F.p : ℝ) ^ n)⁻¹ := by
    conv_lhs => rw [← Set.coe_toFinset s]
    rw [← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one]
    simp [ENNReal.toReal_pow]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => shell_itinerary hF n hX w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.toFinset.card : ℝ) ≤ (F.p : ℝ) ^ n := by
    have := Finset.card_le_univ s.toFinset
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have : 0 ≤ 2 / X := by positivity
  calc (s.toFinset.card : ℝ) * (2 / X) ≤ (F.p : ℝ) ^ n * (2 / X) :=
        mul_le_mul_of_nonneg_right hcard this
    _ = 2 * (F.p : ℝ) ^ n / X := by ring

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
