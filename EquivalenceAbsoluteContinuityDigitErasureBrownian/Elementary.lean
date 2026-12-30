/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Basic
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary facts: the map, the constants, the letters and the series

For an admissible table `F`:

* `Table.T_spec`: `T` is the exact quotient and is positive on positive integers.
* `Table.mu_pos`, `Table.sigma_pos`, `Table.drift_ne_zero`.
* The letters are i.i.d., so by the strong law `S_n / n → μ` almost surely
  (`Table.expSum_div_tendsto_ae`, for any table), whence `S_n → ∞` almost surely (`Table.expSum_tendsto_ae`).
* `B_n → B_∞` in `ℤ_q` almost surely (`Table.offset_tendsto_ae`).
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology

namespace Table

/-- On positive integers `T` is the exact quotient `(q^{d_j} n + r_j) / p`, and it is
positive: `p · T(n) = q^{d_j} n + r_j` and `T(n) > 0` for every `n > 0`, where `j = n mod p`. -/
theorem T_spec (F : Table) (hF : F.Admissible) (n : ℕ) (hn : 0 < n) :
    (F.p : ℤ) * (F.T n : ℤ) = (F.q : ℤ) ^ F.d (F.res n) * (n : ℤ) + F.r (F.res n) ∧
      0 < F.T n := by
  set z : ℤ := (F.q : ℤ) ^ F.d (F.res n) * (n : ℤ) + F.r (F.res n) with hz
  have hpos : 0 < z := hF.pos n (F.res n) hn rfl
  have hp : (0 : ℤ) < F.p := by have := F.hp; omega
  have hdvd : (F.p : ℤ) ∣ z := by
    have h1 := hF.cong (F.res n)
    have h2 : (n : ℤ) ≡ ((F.res n).val : ℤ) [ZMOD (F.p : ℤ)] := by
      change (n : ℤ) ≡ ((n % F.p : ℕ) : ℤ) [ZMOD (F.p : ℤ)]
      rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
    have h3 : z ≡ 0 [ZMOD (F.p : ℤ)] :=
      ((Int.ModEq.add_right _ (Int.ModEq.mul_left _ h2))).trans h1
    exact Int.ModEq.dvd h3.symm |> fun h => by simpa using h
  obtain ⟨w, hw⟩ := hdvd
  have hw0 : 0 < w := by
    by_contra h
    push Not at h
    nlinarith
  have hT : F.T n = w.toNat := by
    unfold Table.T
    rw [← hz, hw, Int.mul_ediv_cancel_left _ hp.ne']
  rw [hT, Int.toNat_of_nonneg hw0.le]
  exact ⟨hw.symm, by omega⟩

/-- `p` is a unit of `ℤ_q`, so `Ring.inverse (p : ℤ_q)` in `Table.offset` is `p^{-1}`. -/
theorem isUnit_natCast_p (F : Table) (hF : F.Admissible) : IsUnit (F.p : QAdic F.q) :=
  isUnit_natCast_of_coprime hF.coprime

/-- The partial sums `Σ_{i<n} a_i q^i` converge in `ℤ_q` to `fromDigits q a`, for every
sequence `a` of natural numbers. -/
theorem fromDigits_tendsto (q : ℕ) (a : ℕ → ℕ) :
    Tendsto (fun n => ((∑ i ∈ Finset.range n, a i * q ^ i : ℕ) : QAdic q)) atTop
      (𝓝 (fromDigits q a)) := by
  rw [fromDigits_eq]
  exact tendsto_partialSum a

/-- Some exponent is positive, because the exponents are not all equal. -/
theorem exists_d_pos (F : Table) (hF : F.Admissible) : ∃ j, 0 < F.d j := by
  obtain ⟨i, j, hij⟩ := hF.nonconst
  by_cases hi : F.d i = 0
  · exact ⟨j, by omega⟩
  · exact ⟨i, by omega⟩

theorem p_pos_real (F : Table) : (0 : ℝ) < F.p := by
  have := F.hp; exact_mod_cast (by omega : 0 < F.p)

/-- `μ > 0`: the mean exponent is positive. -/
theorem mu_pos (F : Table) (hF : F.Admissible) : 0 < F.mu := by
  obtain ⟨j, hj⟩ := F.exists_d_pos hF
  unfold Table.mu
  apply div_pos _ F.p_pos_real
  calc (0 : ℝ) < F.d j := by exact_mod_cast hj
    _ ≤ ∑ i, (F.d i : ℝ) :=
      Finset.single_le_sum (f := fun i => (F.d i : ℝ)) (fun i _ => by positivity)
        (Finset.mem_univ j)

theorem log_q_pos (F : Table) (hF : F.Admissible) : 0 < Real.log F.q :=
  Real.log_pos (by have := hF.two_le_q; exact_mod_cast (by omega : 1 < F.q))

/-- `σ > 0`. -/
theorem sigma_pos (F : Table) (hF : F.Admissible) : 0 < F.sigma := by
  obtain ⟨i, j, hij⟩ := hF.nonconst
  have hk : ∃ k, (F.d k : ℝ) - F.mu ≠ 0 := by
    by_contra h
    push Not at h
    have := (h i).trans (h j).symm
    exact hij (by exact_mod_cast (sub_left_inj.mp this))
  obtain ⟨k, hk⟩ := hk
  unfold Table.sigma
  refine mul_pos (F.log_q_pos hF) (Real.sqrt_pos.mpr (div_pos ?_ F.p_pos_real))
  calc (0 : ℝ) < ((F.d k : ℝ) - F.mu) ^ 2 := by positivity
    _ ≤ ∑ i, ((F.d i : ℝ) - F.mu) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((F.d i : ℝ) - F.mu) ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ k)

/-- `v = 0` is impossible. -/
theorem drift_ne_zero (F : Table) (hF : F.Admissible) : F.v ≠ 0 := by
  intro hv
  set s : ℕ := ∑ j, F.d j with hs
  obtain ⟨j, hj⟩ := F.exists_d_pos hF
  have hs1 : 1 ≤ s := le_trans hj (Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_univ j))
  have hp0 := F.p_pos_real
  have hq0 : (0 : ℝ) < F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 0 < F.q)
  have hlog : Real.log ((F.p : ℝ) ^ F.p) = Real.log ((F.q : ℝ) ^ s) := by
    rw [Real.log_pow, Real.log_pow]
    unfold Table.v Table.mu at hv
    have : (s : ℝ) = ∑ j, (F.d j : ℝ) := by rw [hs]; push_cast; rfl
    rw [this]
    field_simp at hv
    linarith
  have heq : F.p ^ F.p = F.q ^ s := by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog
    exact_mod_cast this
  have hc : Nat.Coprime (F.q ^ s) F.q := by
    rw [← heq]; exact Nat.Coprime.pow_left _ hF.coprime
  have h1 : F.q = 1 := by
    have := Nat.Coprime.coprime_dvd_left (dvd_pow_self F.q (by omega)) hc
    simpa using this
  have := hF.two_le_q
  omega

/-! ## The letters -/

/-- The coordinates of `F.letters` are independent. -/
theorem iIndepFun_letters (F : Table) :
    iIndepFun (fun i (J : ℕ → Fin F.p) => J i) F.letters := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  unfold letters
  congr 1
  funext i
  exact ((measurePreserving_eval_infinitePi
    (fun _ => uniformOn (Set.univ : Set (Fin F.p))) i).map_eq).symm

/-- Every coordinate of `F.letters` has the law of the first one. -/
theorem identDistrib_letters (F : Table) (i : ℕ) :
    IdentDistrib (fun J : ℕ → Fin F.p => J i) (fun J => J 0) F.letters F.letters where
  aemeasurable_fst := (measurable_pi_apply i).aemeasurable
  aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
  map_eq := by
    unfold letters
    rw [(measurePreserving_eval_infinitePi _ i).map_eq,
      (measurePreserving_eval_infinitePi _ 0).map_eq]

/-- The mean of `d_J` for a uniform letter `J` is `μ`. -/
theorem integral_d_letters (F : Table) :
    ∫ J, (F.d (J 0) : ℝ) ∂F.letters = F.mu := by
  have hmap : F.letters.map (fun J : ℕ → Fin F.p => J 0) =
      uniformOn (Set.univ : Set (Fin F.p)) := by
    unfold letters; exact (measurePreserving_eval_infinitePi _ 0).map_eq
  rw [← integral_map (μ := F.letters) (φ := fun J : ℕ → Fin F.p => J 0)
    (f := fun j => (F.d j : ℝ)) (measurable_pi_apply 0).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, hmap, integral_fintype]
  unfold Table.mu
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul]
  field_simp
  exact .of_finite

/-- The strong law: `S_n / n → μ` almost surely. -/
theorem expSum_div_tendsto_ae (F : Table) :
    ∀ᵐ J ∂F.letters, Tendsto (fun n : ℕ => (F.expSum n J : ℝ) / n) atTop (𝓝 F.mu) := by
  have h := strong_law_ae (μ := F.letters) (fun i (J : ℕ → Fin F.p) => (F.d (J i) : ℝ))
    (Integrable.of_bound ((measurable_of_finite (fun x => (F.d x : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable (∑ j, (F.d j : ℝ)) (ae_of_all _ fun J => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Finset.single_le_sum (f := fun j => (F.d j : ℝ)) (fun j _ => by positivity)
          (Finset.mem_univ _))) (fun i j hij => ((F.iIndepFun_letters).comp
      (fun _ x => (F.d x : ℝ)) (fun _ => measurable_of_finite _)).indepFun hij)
    (fun i => (F.identDistrib_letters i).comp (measurable_of_finite (fun x => (F.d x : ℝ))))
  rw [integral_d_letters] at h
  filter_upwards [h] with J hJ
  refine hJ.congr fun n => ?_
  unfold Table.expSum
  push_cast
  rw [smul_eq_mul, div_eq_inv_mul]

/-- Almost surely `S_n → ∞`. -/
theorem expSum_tendsto_ae (F : Table) (hF : F.Admissible) :
    ∀ᵐ J ∂F.letters, Tendsto (fun n => F.expSum n J) atTop atTop := by
  filter_upwards [F.expSum_div_tendsto_ae] with J hJ
  have hr : Tendsto (fun n : ℕ => (F.expSum n J : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ => (F.expSum n J : ℝ) / n * n) atTop atTop :=
      Tendsto.pos_mul_atTop (F.mu_pos hF) hJ tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  exact tendsto_natCast_atTop_iff.mp hr

end Table

/-! ## The series `B_n` -/

section Series

variable {q : ℕ}

/-- `AdicCompletion.eval` at level `m`, as an additive map on `ℤ_q`. -/
noncomputable def evalAdd (q m : ℕ) :
    QAdic q →+ ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ m • ⊤ : Submodule ℤ ℤ) where
  toFun x := AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m x
  map_zero' := map_zero (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m)
  map_add' x y := map_add (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m) x y

/-- Multiples of `q^S` vanish at every level `m ≤ S`. -/
theorem eval_zsmul_eq_zero {m S : ℕ} (h : m ≤ S)
    (y : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m (((q : ℤ) ^ S) • y) = 0 := by
  rw [(AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m).map_smul]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m y)
  rw [← hw, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_level_iff,
    smul_eq_mul]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ h) _

theorem eval_qpow_mul_eq_zero {m S : ℕ} (h : m ≤ S) (y : QAdic q) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m ((q : QAdic q) ^ S * y) = 0 := by
  have hc : (q : QAdic q) ^ S * y = ((q : ℤ) ^ S : ℤ) • y := by
    rw [zsmul_eq_mul]; push_cast; rfl
  rw [hc]
  exact eval_zsmul_eq_zero h y

theorem evalAdd_qpow_mul_eq_zero {m S : ℕ} (h : m ≤ S) (y : QAdic q) :
    evalAdd q m ((q : QAdic q) ^ S * y) = 0 :=
  eval_qpow_mul_eq_zero h y

/-- A sequence of `ℤ_q` that is eventually constant at every level converges. -/
theorem exists_tendsto_of_eventually_const (f : ℕ → QAdic q)
    (h : ∀ m, ∃ N, ∀ n ≥ N, AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m (f n) =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m (f N)) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  choose N hN using h
  let g : ℕ → AdicCompletion (Ideal.span {(q : ℤ)}) ℤ := f
  have hN' : ∀ m n, N m ≤ n → (g n).val m = (g (N m)).val m := fun m n hn => hN m n hn
  have key : ∀ m n, m ≤ n → (g (N n)).val m = (g (N m)).val m := by
    intro m n hmn
    have h1 := hN' n (max (N n) (N m)) (le_max_left _ _)
    have h2 := hN' m (max (N n) (N m)) (le_max_right _ _)
    rw [← h2, ← AdicCompletion.transitionMap_comp_eval_apply _ _ hmn, ← h1,
      AdicCompletion.transitionMap_comp_eval_apply]
  let x : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ := ⟨fun m => (g (N m)).val m, by
    intro m n hmn
    change AdicCompletion.transitionMap _ _ hmn ((g (N n)).val n) = (g (N m)).val m
    rw [AdicCompletion.transitionMap_comp_eval_apply, key m n hmn]⟩
  refine ⟨x, (tendsto_nhds_iff f x).mpr fun m => ?_⟩
  filter_upwards [eventually_ge_atTop (N m)] with n hn
  exact hN m n hn

end Series

namespace Table

theorem expSum_mono (F : Table) (J : ℕ → Fin F.p) : Monotone fun n => F.expSum n J :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- `B_n` is constant at level `m` once `S_N ≥ m`. -/
theorem eval_offset_eq (F : Table) (J : ℕ → Fin F.p) {m N n : ℕ} (hN : m ≤ F.expSum N J)
    (hn : N ≤ n) :
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ m (F.offset n J) =
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ m (F.offset N J) := by
  change evalAdd F.q m (F.offset n J) = evalAdd F.q m (F.offset N J)
  unfold Table.offset
  rw [← Finset.sum_range_add_sum_Ico
    (fun i => (F.q : QAdic F.q) ^ F.expSum i J * Ring.inverse (F.p : QAdic F.q) ^ (i + 1) *
      (F.r (J i) : QAdic F.q)) hn, map_add, add_eq_left, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mul_assoc]
  exact evalAdd_qpow_mul_eq_zero (hN.trans (F.expSum_mono J (Finset.mem_Ico.mp hi).1)) _

/-- Almost surely `B_n → B_∞` in `ℤ_q`: `Table.offsetLimit` is the limit of the series. -/
theorem offset_tendsto_ae (F : Table) (hF : F.Admissible) :
    ∀ᵐ J ∂F.letters, Tendsto (fun n => F.offset n J) atTop (𝓝 (F.offsetLimit J)) := by
  filter_upwards [F.expSum_tendsto_ae hF] with J hJ
  obtain ⟨x, hx⟩ := exists_tendsto_of_eventually_const (fun n => F.offset n J) fun m => by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hJ m).exists_forall_of_atTop
    exact ⟨N, fun n hn => F.eval_offset_eq J (hN N le_rfl) hn⟩
  exact tendsto_nhds_limUnder ⟨x, hx⟩

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
