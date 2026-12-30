/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.SanitySupport
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Sanity theorems (`EquivalenceAbsoluteContinuityDigitErasureBrownian.Sanity`)

Named theorems only (no `example`), no `sorry`, standard axioms only.

1. Witnesses: for every theorem of `Challenge.lean` with binders, the proposition
   `∃ b₁, …, ∃ bₙ, True` over its binders and hypotheses, in order.
2. An affirmative and a negative test of every definition of `Challenge.lean`.

The tables used below:

* `classicalT = (2, 3, d = (0, 1), r = (0, 1))`: the map `n ↦ n/2` or `(3n+1)/2`. It is
  admissible and has `v = log 2 − (1/2) log 3 > 0`.
* `fiveT = (2, 5, d = (0, 1), r = (0, 1))`: admissible with `v = log 2 − (1/2) log 5 < 0`.
* `idT = (2, 2, d = (1, 1), r = (0, 0))`: `T(n) = n`, so `τ_y(n) = ∞` for `n > y`; here
  `v = 0` (the exponents are constant, so the table is not admissible).
* `oneT = (2, 0, d = (1, 1), r = (2, 2))`: `T(n) = 1` for every `n` (not admissible).
* `halfT = (2, 1, d = (0, 0), r = (0, 1))`: `T(n) = ⌈n/2⌉`, with `v = log 2` and `σ = 0` (not
  admissible). The properties (iv), (a) and (d) are tested affirmatively on it.
* `zeroOffT = (2, 3, d = (0, 1), r = (0, 0))`: all offsets zero, so `B_n = 0`.
* `qOneT = (2, 1, d = (0, 1), r = (0, 1))`: `q = 1`, so `log q = 0`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian.Sanity

open EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

local notation "classicalT" => (Table.mk 2 3 le_rfl (![0, 1]) (![0, 1]))
local notation "fiveT" => (Table.mk 2 5 le_rfl (![0, 1]) (![0, 1]))
local notation "idT" => (Table.mk 2 2 le_rfl (fun _ => 1) (fun _ => 0))
local notation "oneT" => (Table.mk 2 0 le_rfl (fun _ => 1) (fun _ => 2))
local notation "halfT" => (Table.mk 2 1 le_rfl (fun _ => 0) (![0, 1]))
local notation "zeroOffT" => (Table.mk 2 3 le_rfl (![0, 1]) (fun _ => 0))
local notation "qOneT" => (Table.mk 2 1 le_rfl (![0, 1]) (![0, 1]))

/-! ## 1. Witnesses -/

/-- The table of the classical `3n+1` map is admissible. -/
theorem classicalT_admissible : (Table.Admissible classicalT) where
  two_le_q := by norm_num
  coprime := by norm_num
  nonconst := ⟨0, 1, by decide⟩
  cong := by decide
  pos := by
    intro n j hn _
    fin_cases j <;> simp [hn]

/-- The table `fiveT` is admissible. -/
theorem fiveT_admissible : (Table.Admissible fiveT) where
  two_le_q := by norm_num
  coprime := by norm_num
  nonconst := ⟨0, 1, by decide⟩
  cong := by decide
  pos := by
    intro n j hn _
    fin_cases j <;> simp [hn]

theorem classicalT_v_pos : 0 < (Table.v classicalT) := by
  have h1 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp [Table.v, Table.mu, Fin.sum_univ_two]
  linarith

theorem fiveT_v_neg : (Table.v fiveT) < 0 := by
  have h1 : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp [Table.v, Table.mu, Fin.sum_univ_two]
  linarith

/-- Witness for the theorems with binders `(F : Table) (hF : F.Admissible)`:
`Table.isUnit_natCast_p`, `Table.mu_pos`, `Table.sigma_pos`, `Table.expSum_tendsto_ae`,
`Table.offset_tendsto_ae`, `Table.drift_ne_zero`,
`Table.drift_pos_iff_absolutelyContinuous`, `Table.drift_pos_iff_uniform_erasure` and
`Table.drift_pos_iff_clock_coupling`. -/
theorem admissible_nonvacuous : ∃ (F : Table) (_ : F.Admissible), True :=
  ⟨classicalT, classicalT_admissible, trivial⟩

/-- Witness for `Table.T_spec`. -/
theorem T_spec_nonvacuous : ∃ (F : Table) (_ : F.Admissible) (n : ℕ) (_ : 0 < n), True :=
  ⟨classicalT, classicalT_admissible, 1, Nat.one_pos, trivial⟩

set_option linter.unusedVariables false in
/-- Witness for `Table.fromDigits_tendsto` (its binders are a natural number and a sequence). -/
theorem fromDigits_tendsto_nonvacuous : ∃ (q : ℕ) (a : ℕ → ℕ), True :=
  ⟨3, fun _ => 0, trivial⟩

/-- Witness for `Table.offsetLaw_mutuallySingular_of_drift_neg`. -/
theorem drift_neg_nonvacuous : ∃ (F : Table) (_ : F.Admissible) (_ : F.v < 0), True :=
  ⟨fiveT, fiveT_admissible, fiveT_v_neg, trivial⟩

/-- Witness for `Table.clock_coefficients`, `Table.entrance_limit`, `Table.joint_coupling`,
`Table.deadline` and `Table.conditional_path_limit`. -/
theorem drift_pos_nonvacuous : ∃ (F : Table) (_ : F.Admissible) (_ : 0 < F.v), True :=
  ⟨classicalT, classicalT_admissible, classicalT_v_pos, trivial⟩

set_option linter.unusedVariables false in
/-- Witness for `branchPowerClassification`, with the data of the `3n+1` map. -/
theorem branchPowerClassification_nonvacuous :
    ∃ (p q : ℕ) (hp : 2 ≤ p) (_ : 2 ≤ q) (_ : Nat.Coprime p q) (d : Fin p → ℕ) (r : Fin p → ℤ)
      (_ : ∃ i j, d i ≠ d j)
      (_ : ∀ j : Fin p, (q : ℤ) ^ d j * (j.val : ℤ) + r j ≡ 0 [ZMOD (p : ℤ)])
      (_ : ∀ (n : ℕ) (j : Fin p), 0 < n → n % p = j.val → 0 < (q : ℤ) ^ d j * (n : ℤ) + r j),
      True :=
  ⟨2, 3, le_rfl, classicalT_admissible.two_le_q, classicalT_admissible.coprime, ![0, 1],
    ![0, 1], classicalT_admissible.nonconst, classicalT_admissible.cong,
    classicalT_admissible.pos, trivial⟩

/-! ## 2. Definition tests -/

/-! ### The table and the map -/

theorem table_p : (Table.p classicalT) = 2 := rfl

theorem table_q_ne : (Table.q classicalT) ≠ 2 := by decide

/-- `idT` is not admissible: its exponents are constant. -/
theorem idT_not_admissible : ¬ (Table.Admissible idT) := fun h => by
  obtain ⟨i, j, hij⟩ := h.nonconst
  exact hij rfl

theorem res_five : (Table.res classicalT) 5 = 1 := by decide

theorem res_five_ne : (Table.res classicalT) 5 ≠ 0 := by decide

/-- `T(5) = (3·5 + 1)/2 = 8` and `T(4) = 2`, `T(2) = 1`. -/
theorem T_values : (Table.T classicalT) 5 = 8 ∧ (Table.T classicalT) 4 = 2 ∧ (Table.T classicalT) 2 = 1 := by
  decide

theorem T_five_ne : (Table.T classicalT) 5 ≠ 5 := by decide

theorem mu_classical : (Table.mu classicalT) = 1 / 2 := by
  simp [Table.mu, Fin.sum_univ_two]

theorem mu_classical_ne : (Table.mu classicalT) ≠ 1 := by
  rw [mu_classical]; norm_num

theorem v_classical : (Table.v classicalT) = Real.log 2 - Real.log 3 / 2 := by
  simp [Table.v, Table.mu, Fin.sum_univ_two]; ring

theorem v_classical_ne : (Table.v classicalT) ≠ 0 := classicalT_v_pos.ne'

theorem sigma_classical : (Table.sigma classicalT) = Real.log 3 / 2 := by
  have h : ((((![0, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ) - (classicalT).mu) ^ 2 +
      ((((![0, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) - (classicalT).mu) ^ 2 = 2 * (1 / 2) ^ 2 := by
    rw [mu_classical]; norm_num
  simp only [Table.sigma, Fin.sum_univ_two]
  rw [h]
  have : (2 * (1 / 2 : ℝ) ^ 2) / ((2 : ℕ) : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  push_cast
  ring

theorem sigma_classical_ne : (Table.sigma classicalT) ≠ 0 := by
  rw [sigma_classical]
  have : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

/-! ### First passage, words and the vector `V_k` -/

theorem classicalT_iter4 : (Table.T classicalT)^[0] 4 = 4 ∧ (Table.T classicalT)^[1] 4 = 2 ∧
    (Table.T classicalT)^[2] 4 = 1 := by
  decide

/-- `4 → 2 → 1`: the first passage below `1` from `4` takes two steps. -/
theorem tau_classical : (Table.tau classicalT) 1 4 = 2 := by
  have h := (classicalT).tau_eq_coe (y := 1) (x := 4) (s := 2)
    (by rw [classicalT_iter4.2.2]; norm_num) (by
      intro a ha
      interval_cases a
      · rw [classicalT_iter4.1]; norm_num
      · rw [classicalT_iter4.2.1]; norm_num)
  exact h

theorem tau_classical_ne : (Table.tau classicalT) 1 4 ≠ 1 := by
  rw [tau_classical]; decide

theorem idT_T (n : ℕ) : (Table.T idT) n = n := by
  simp [Table.T]

theorem idT_iter (a n : ℕ) : (Table.T idT)^[a] n = n :=
  Function.iterate_fixed (idT_T n) a

/-- For the identity map `τ_y(n) = ∞` when `n > y`. -/
theorem tau_idT {y : ℝ} {n : ℕ} (h : y < n) : (Table.tau idT) y n = ⊤ :=
  (idT).tau_eq_top fun a => by rw [idT_iter]; exact h

theorem tau_idT_ne : (Table.tau idT) 1 4 ≠ 2 := by
  rw [tau_idT (by norm_num)]; decide

theorem hit_classical : (Table.hit classicalT) 1 4 = .height 1 := by
  rw [(classicalT).hit_eq_some (s := 2) tau_classical, classicalT_iter4.2.2]

/-- For the identity map the entrance height from `4` below `1` is the cemetery. -/
theorem hit_idT_ne : (Table.hit idT) 1 4 ≠ .height 4 := by
  rw [(idT).hit_eq_cemetery (tau_idT (by norm_num))]; simp

theorem hit_idT_le {y : ℝ} {n : ℕ} (h : (n : ℝ) ≤ y) : (Table.hit idT) y n = .height n := by
  rw [(idT).hit_eq_some (s := 0) (by simpa using (idT).tau_eq_zero h)]; rfl

/-- Along `4, 2` (the steps before the passage) the residue word `0` occurs twice. -/
theorem wordCount_classical : (Table.wordCount classicalT) 1 1 4 ![0] = 2 := by
  have h : (classicalT).tau 1 4 = ((2 : ℕ) : ℕ∞) := tau_classical
  rw [Table.wordCount, h, ENat.toNat_natCast]
  decide

theorem wordCount_classical_ne : (Table.wordCount classicalT) 1 1 4 ![1] ≠ 2 := by
  have h : (classicalT).tau 1 4 = ((2 : ℕ) : ℕ∞) := tau_classical
  rw [Table.wordCount, h, ENat.toNat_natCast]
  decide

/-- The clock coordinate of `V_1(4, 1)` for the source `X = 1` is `τ_1(4) − log(1/1)/v = 2`. -/
theorem Vk_clock : (Table.Vk classicalT) 1 1 4 1 none = 2 := by
  have h : (classicalT).tau 1 4 = ((2 : ℕ) : ℕ∞) := tau_classical
  simp [Table.Vk, h]

/-- The word coordinate of `V_1(4, 1)` at `w = 0` is `C_0 − 2^{-1} τ = 2 − 1 = 1`. -/
theorem Vk_word : (Table.Vk classicalT) 1 1 4 1 (some ![0]) = 1 := by
  have h : (classicalT).tau 1 4 = ((2 : ℕ) : ℕ∞) := tau_classical
  simp only [Table.Vk, h, ENat.toNat_natCast]
  change (((classicalT).wordCount 1 1 4 ![0] : ℕ) : ℝ) - ((2 : ℝ) ^ 1)⁻¹ * ((2 : ℕ) : ℝ) = 1
  rw [wordCount_classical]
  norm_num

theorem Vk_word_ne : (Table.Vk classicalT) 1 1 4 1 (some ![0]) ≠ 0 := by
  rw [Vk_word]; norm_num

/-! ### The shell and total variation -/


/-- The shell of `X = 3` is uniform on `{3, 4, 5}`. -/
theorem shell_three : shell 3 {3} = 1 / 3 := by
  rw [shell, shell_three_set, ← Finset.coe_singleton, uniformOn_apply_finset]
  norm_num

theorem shell_three_ne : shell 3 {2} ≠ 1 / 3 := by
  rw [shell, shell_three_set, ← Finset.coe_singleton, uniformOn_apply_finset]
  norm_num
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top).symm

theorem tvSup_dirac_bool : tvSup (Measure.dirac true) (Measure.dirac false) = 1 := by
  apply le_antisymm (tvSup_le_one _ _)
  have h := le_tvSup (Measure.dirac true) (Measure.dirac false) (measurableSet_singleton true)
  simpa [measureReal_def] using h

theorem tvSup_dirac_bool_ne : tvSup (Measure.dirac true) (Measure.dirac false) ≠ 0 := by
  rw [tvSup_dirac_bool]; norm_num

/-! ### Letters, covariances and Brownian motion -/


/-- Under `lettersZ` the letter `I_0` is uniform on `{0, 1}`. -/
theorem lettersZ_half : (Table.lettersZ classicalT) {I | I 0 = 0} = 1 / 2 :=
  ((classicalT).lettersZ_eval 0 {0}).trans (uniformOn_fin_two 0)

theorem lettersZ_half_ne : (Table.lettersZ classicalT) {I | I 0 = 0} ≠ 1 := by
  rw [lettersZ_half]; norm_num

theorem Yvec_none : (Table.Yvec classicalT) 1 0 (fun _ => 0) none = -1 / 2 := by
  simp [Table.Yvec, mu_classical]; norm_num

theorem Yvec_some : (Table.Yvec classicalT) 1 0 (fun _ => 0) (some ![0]) = 1 / 2 := by
  simp [Table.Yvec]; norm_num

theorem Yvec_some_ne : (Table.Yvec classicalT) 1 0 (fun _ => 1) (some ![0]) ≠ 1 / 2 := by
  simp [Table.Yvec]; norm_num

theorem Yvec_zero_some (F : Table) (i : ℤ) (I : ℤ → Fin F.p) (w : Fin 0 → Fin F.p) :
    F.Yvec 0 i I (some w) = 0 := by
  simp [Table.Yvec]

theorem Gamma_zero_some (F : Table) (o : Option (Fin 0 → Fin F.p)) (w : Fin 0 → Fin F.p) :
    F.Gamma 0 (some w) o = 0 ∧ F.Gamma 0 o (some w) = 0 := by
  simp [Table.Gamma, Yvec_zero_some]

/-- `Γ_0` at the clock coordinate is the variance `1/4` of `d_{I_0} ∈ {0, 1}`. -/
theorem Gamma_classical : (Table.Gamma classicalT) 0 none none = 1 / 4 := by
  have h : ∀ I : ℤ → Fin 2, (classicalT).Yvec 0 0 I none * (classicalT).Yvec 0 0 I none =
      1 / 4 := by
    intro I
    simp only [Table.Yvec, mu_classical]
    generalize I 0 = j
    fin_cases j <;> norm_num
  simp only [Table.Gamma, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
  rw [integral_congr_ae (Filter.Eventually.of_forall h)]
  simp

theorem Gamma_classical_ne : (Table.Gamma classicalT) 0 none none ≠ 0 := by
  rw [Gamma_classical]; norm_num

theorem scaleD_qOne : (Table.scaleD qOneT) 0 none = 0 := by
  simp [Table.scaleD]

theorem scaleD_classical_ne : (Table.scaleD classicalT) 0 none ≠ 0 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hv : 0 < (classicalT).v ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos classicalT_v_pos _
  simp only [Table.scaleD]
  push_cast
  positivity

theorem SigmaCov_apply (F : Table) (k : ℕ) (o o' : Option (Fin k → Fin F.p)) :
    F.SigmaCov k o o' = F.scaleD k o * F.Gamma k o o' * F.scaleD k o' := by
  simp [Table.SigmaCov, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- With `q = 1` the clock scale `log q / v^{3/2}` vanishes, and so does `Σ_0`. -/
theorem SigmaCov_qOne : (Table.SigmaCov qOneT) 0 = 0 := by
  ext o o'
  rw [SigmaCov_apply]
  rcases o with _ | w
  · simp [scaleD_qOne]
  · simp [(Gamma_zero_some _ o' w).1]

theorem SigmaCov_classical_ne : (Table.SigmaCov classicalT) 0 ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h none) none
  rw [SigmaCov_apply, Gamma_classical] at h1
  have := scaleD_classical_ne
  simp at h1
  exact this h1

/-- The zero process is a Brownian motion with covariance `0`. -/
theorem isBrownianCov_zero :
    IsBrownianCov (fun (_ : unitInterval) (_ : Unit) => (0 : EuclideanSpace ℝ Unit))
      (0 : Matrix Unit Unit ℝ) (Measure.dirac ()) where
  gaussian := ⟨fun I => ⟨aemeasurable_const, by
    rw [Measure.map_const]
    simp only [measure_univ, one_smul]
    infer_instance⟩⟩
  zero := Filter.Eventually.of_forall fun _ => rfl
  cont := Filter.Eventually.of_forall fun _ => continuous_const
  mean := fun _ _ => by simp
  cov := fun _ _ _ _ => by simp

/-- The zero process is not a Brownian motion with covariance `1`. -/
theorem not_isBrownianCov_zero_one :
    ¬ IsBrownianCov (fun (_ : unitInterval) (_ : Unit) => (0 : EuclideanSpace ℝ Unit))
      (1 : Matrix Unit Unit ℝ) (Measure.dirac ()) := fun h => by
  have := h.cov 1 1 () ()
  simp at this

/-! ### `q`-adic integers, digits and Haar measure -/

theorem qadic3_zero_ne_one : (0 : QAdic 3) ≠ 1 := by
  intro h
  rw [← Nat.cast_zero (R := QAdic 3), ← Nat.cast_one (R := QAdic 3)] at h
  have h1 := congrArg (AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) ℤ 1) h
  rw [eval_natCast, eval_natCast, mk_eq_mk_iff] at h1
  norm_num at h1

/-- `2` is a unit of `ℤ_3`. -/
theorem qadic3_two_isUnit : IsUnit ((2 : ℕ) : QAdic 3) :=
  isUnit_natCast_of_coprime (by norm_num)

/-- The digit sequence `2, 0, 0, …`. -/
theorem digit_two : digit 3 (fromDigits 3 fun i => if i = 0 then 2 else 0) 0 = 2 := by
  rw [digit_fromDigits _ (fun i => by split <;> norm_num)]
  rfl

theorem digit_two_ne : digit 3 (fromDigits 3 fun i => if i = 0 then 2 else 0) 1 ≠ 2 := by
  rw [digit_fromDigits _ (fun i => by split <;> norm_num)]
  decide

/-- The digit sequence `1, 0, 0, …` is the element `1`. -/
theorem fromDigits_one : fromDigits 3 (fun i => if i = 0 then 1 else 0) = 1 := by
  apply qadic_ext
  intro n
  rw [eval_fromDigits, ← Nat.cast_one (R := QAdic 3), eval_natCast, mk_eq_mk_iff]
  rcases n with _ | n
  · simp
  · simp [Finset.sum_ite_eq']

theorem fromDigits_zero : fromDigits 3 (fun _ => 0) = 0 := by
  apply qadic_ext
  intro n
  rw [eval_fromDigits, ← Nat.cast_zero (R := QAdic 3), eval_natCast]
  simp

theorem fromDigits_zero_ne : fromDigits 3 (fun _ => 0) ≠ 1 := by
  rw [fromDigits_zero]; exact qadic3_zero_ne_one


/-- Under the digit law the first digit is uniform. -/
theorem digitsLaw_third : digitsLaw 3 {a | a 0 = 0} = 1 / 3 :=
  (digitsLaw_eval (by norm_num) 0 {0}).trans (uniformOn_fin_three 0)

theorem digitsLaw_third_ne : digitsLaw 3 {a | a 0 = 0} ≠ 1 := by
  rw [digitsLaw_third]; norm_num

/-- The digit law on the empty alphabet `Fin 0` is not a probability measure. -/
theorem not_isProbabilityMeasure_digitsLaw_zero : ¬ IsProbabilityMeasure (digitsLaw 0) := by
  intro h
  have : IsEmpty (ℕ → Fin 0) := ⟨fun a => (a 0).elim0⟩
  have h1 := h.measure_univ
  rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at h1
  exact zero_ne_one h1

/-- The set `3 ℤ_3` of multiples of `3`. -/
theorem haar_three_mult :
    haar 3 {x | AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) ℤ 1 x =
      Submodule.Quotient.mk 0} = 1 / 3 := by
  rw [haar, Measure.map_apply measurable_fromDigits_fin (measurableSet_eval_eq 1 _)]
  have : (fun a : ℕ → Fin 3 => fromDigits 3 fun i => (a i : ℕ)) ⁻¹'
      {x | AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) ℤ 1 x = Submodule.Quotient.mk 0} =
      (fun a : ℕ → Fin 3 => a 0) ⁻¹' {0} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [eval_fromDigits, mk_eq_mk_iff]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, sub_zero]
    generalize a 0 = j
    fin_cases j <;> decide
  rw [this]
  exact (digitsLaw_eval (by norm_num) 0 {0}).trans (uniformOn_fin_three 0)

theorem dirac_zero_mult :
    Measure.dirac (0 : QAdic 3) {x | AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) ℤ 1 x =
      Submodule.Quotient.mk 0} = 1 := by
  rw [Measure.dirac_apply' _ (measurableSet_eval_eq 1 _), Set.indicator_of_mem]
  · rfl
  · show AdicCompletion.eval _ ℤ 1 (0 : AdicCompletion (Ideal.span {((3 : ℕ) : ℤ)}) ℤ) =
      Submodule.Quotient.mk 0
    rw [map_zero, Submodule.Quotient.mk_zero]

theorem haar_ne_dirac : haar 3 ≠ Measure.dirac 0 := by
  intro h
  have h1 := haar_three_mult
  rw [h, dirac_zero_mult] at h1
  have h2 : (1 : ℝ≥0∞) / 3 < 1 := by
    rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  rw [← h1] at h2
  exact lt_irrefl _ h2

theorem isProbabilityMeasure_haar_three : IsProbabilityMeasure (haar 3) :=
  isProbabilityMeasure_haar (by norm_num)

/-- Keeping the first digit of `u = 2 + 0·3 + …` and refreshing the rest with zeros
returns `u`. -/
theorem refresh_keep :
    refresh 3 1 (fromDigits 3 fun i => if i = 0 then 2 else 0) (fun _ => 0) =
      fromDigits 3 fun i => if i = 0 then 2 else 0 := by
  unfold refresh
  congr 1
  funext i
  rw [digit_fromDigits _ (fun i => by split <;> norm_num)]
  by_cases h : i = 0 <;> simp [h]

/-- Erasing every digit of `u = 2 + 0·3 + …` and refreshing with zeros gives `0 ≠ u`. -/
theorem refresh_erase_ne :
    refresh 3 0 (fromDigits 3 fun i => if i = 0 then 2 else 0) (fun _ => 0) ≠
      fromDigits 3 fun i => if i = 0 then 2 else 0 := by
  intro h
  have h1 := congrArg (AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) ℤ 1) h
  rw [refresh, eval_fromDigits, eval_fromDigits, mk_eq_mk_iff] at h1
  norm_num at h1

/-! ### Words in lists, letters, offsets and marks -/

theorem listWordCount_test : listWordCount 1 [(0 : Fin 2), 0, 1] ![0] = 2 := by decide

/-- Overlapping occurrences are counted. -/
theorem listWordCount_overlap : listWordCount 2 [(0 : Fin 2), 0, 0] ![0, 0] = 2 := by decide

theorem listWordCount_ne : listWordCount 2 [(0 : Fin 2), 0, 0] ![0, 0] ≠ 1 := by decide

theorem letters_half : (Table.letters classicalT) {J | J 0 = 1} = 1 / 2 :=
  ((classicalT).letters_eval 0 {1}).trans (uniformOn_fin_two 1)

theorem letters_half_ne : (Table.letters classicalT) {J | J 0 = 1} ≠ 1 := by
  rw [letters_half]; norm_num

theorem expSum_test : (Table.expSum classicalT) 3 (fun _ => 1) = 3 := by decide

theorem expSum_ne : (Table.expSum classicalT) 3 (fun i => if i = 0 then 1 else 0) ≠ 3 := by decide

/-- `B_1 = p^{-1} r_{J_1}`: with `J_1 = 1`, `p B_1 = r_1 = 1`. -/
theorem offset_one : ((2 : ℕ) : QAdic 3) * (Table.offset classicalT) 1 (fun _ => 1) = 1 := by
  have hu : IsUnit ((2 : ℕ) : QAdic 3) := isUnit_natCast_of_coprime (by norm_num)
  simp only [Table.offset, Finset.range_one, Finset.sum_singleton, Table.expSum,
    Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, pow_one]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  simp

theorem offset_one_ne : (Table.offset classicalT) 1 (fun _ => 1) ≠ 0 := by
  intro h
  have := offset_one
  rw [h, mul_zero] at this
  exact qadic3_zero_ne_one this

theorem offset_zeroOff (n : ℕ) (J : ℕ → Fin 2) : (Table.offset zeroOffT) n J = 0 := by
  simp [Table.offset]

theorem offsetLimit_zeroOff (J : ℕ → Fin 2) : (Table.offsetLimit zeroOffT) J = 0 := by
  unfold Table.offsetLimit
  simp only [offset_zeroOff]
  exact tendsto_const_nhds.limUnder_eq

theorem offsetLimit_classical_ne : (Table.offsetLimit classicalT) (fun _ => 0) ≠ 1 := by
  have h : ∀ n, (classicalT).offset n (fun _ => 0) = 0 := fun n => by simp [Table.offset]
  unfold Table.offsetLimit
  simp only [h]
  rw [tendsto_const_nhds.limUnder_eq]
  exact qadic3_zero_ne_one

/-- With zero offsets `B_∞ = 0`, so its law is the point mass at `0`. -/
theorem offsetLaw_zeroOff : (Table.offsetLaw zeroOffT) = Measure.dirac 0 := by
  have h : (zeroOffT).offsetLimit = fun _ => 0 := funext offsetLimit_zeroOff
  rw [Table.offsetLaw, h, Measure.map_const, measure_univ, one_smul]

/-- With zero offsets the law of `B_∞` is not the Haar measure. -/
theorem offsetLaw_zeroOff_ne : (Table.offsetLaw zeroOffT) ≠ haar 3 := by
  rw [offsetLaw_zeroOff]
  exact fun h => haar_ne_dirac h.symm

theorem U_zero (J : ℕ → Fin 2) (R : QAdic 3) : (Table.U classicalT) 0 J R = R := by
  simp [Table.U, Table.offset, Table.expSum]

theorem U_one_ne : (Table.U classicalT) 1 (fun _ => 1) 0 ≠ 0 := by
  simp only [Table.U, mul_zero, add_zero]
  exact offset_one_ne

/-- The forward string `J_2 J_1`. -/
theorem forwardString_test :
    (Table.forwardString classicalT) 2 (fun i => if i = 0 then 0 else 1) = [1, 0] := by decide

theorem forwardString_ne :
    (Table.forwardString classicalT) 2 (fun i => if i = 0 then 0 else 1) ≠ [0, 1] := by decide

/-- With `δ = 0` the reversed prefix in the marks is empty. -/
theorem marks_pre_empty (J : ℕ → Fin 2) : ((Table.marks classicalT) 1 0 2 5 J).pre = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp [Table.marks]

/-- With `δ = 1`, `n = 2`, `m = 5` the reversed prefix has `min(2, 5) = 2` letters. -/
theorem marks_pre_ne : ((Table.marks classicalT) 1 1 2 5 (fun _ => 0)).pre ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [Table.marks] at this

/-- The word counts in the marks: `0` occurs twice in the forward string `0 0`. -/
theorem marks_counts : ((Table.marks classicalT) 1 1 2 5 (fun _ => 0)).counts ![0] = 2 := by
  decide

theorem isProbabilityMeasure_erasureSpace_classical :
    IsProbabilityMeasure (Table.erasureSpace classicalT) :=
  (classicalT).isProbabilityMeasure_erasureSpace (by norm_num)

theorem erasureSpace_ne : (Table.erasureSpace classicalT) ≠ 0 :=
  have := isProbabilityMeasure_erasureSpace_classical
  IsProbabilityMeasure.ne_zero _

theorem isProbabilityMeasure_markedLaw (k : ℕ) (δ : ℝ) (n m : ℕ) :
    IsProbabilityMeasure ((Table.markedLaw classicalT) k δ n m) := by
  have := isProbabilityMeasure_erasureSpace_classical
  unfold Table.markedLaw; infer_instance

theorem markedLaw_ne (k : ℕ) (δ : ℝ) (n m : ℕ) : (Table.markedLaw classicalT) k δ n m ≠ 0 :=
  have := isProbabilityMeasure_markedLaw k δ n m
  IsProbabilityMeasure.ne_zero _

theorem isProbabilityMeasure_refreshedLaw (k : ℕ) (δ : ℝ) (n m : ℕ) :
    IsProbabilityMeasure ((Table.refreshedLaw classicalT) k δ n m) := by
  have := isProbabilityMeasure_erasureSpace_classical
  unfold Table.refreshedLaw; infer_instance

theorem refreshedLaw_ne (k : ℕ) (δ : ℝ) (n m : ℕ) : (Table.refreshedLaw classicalT) k δ n m ≠ 0 :=
  have := isProbabilityMeasure_refreshedLaw k δ n m
  IsProbabilityMeasure.ne_zero _

theorem markedTV_mem (k : ℕ) (δ : ℝ) (n m : ℕ) :
    0 ≤ (Table.markedTV classicalT) k δ n m ∧ (Table.markedTV classicalT) k δ n m ≤ 1 := by
  have := isProbabilityMeasure_markedLaw k δ n m
  have := isProbabilityMeasure_refreshedLaw k δ n m
  exact ⟨tvSup_nonneg _ _, tvSup_le_one _ _⟩

theorem markedTV_not_gt_one (k : ℕ) (δ : ℝ) (n m : ℕ) :
    ¬ 1 < (Table.markedTV classicalT) k δ n m :=
  not_lt.mpr (markedTV_mem k δ n m).2

/-! ### First passage: the properties (iv), (a)–(d) -/


/-- An event containing `{N ≥ X}` has probability `1` when `N` is uniform on the shell. -/
theorem one_le_real_of_hasLaw_shell {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℕ} {X : ℝ} (hX : 1 ≤ X) (hN : HasLaw N (shell X) P)
    {E : Set Ω} (hE : ∀ ω, X ≤ (N ω : ℝ) → ω ∈ E) : 1 ≤ P.real E := by
  have h1 : P (N ⁻¹' {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}) = 1 := by
    rw [← Measure.map_apply_of_aemeasurable hN.aemeasurable (MeasurableSet.of_discrete),
      hN.map_eq]
    exact shell_support hX
  have h2 : P.real (N ⁻¹' {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}) = 1 := by
    rw [measureReal_def, h1, ENNReal.toReal_one]
  rw [← h2]
  exact measureReal_mono (fun ω hω => hE ω hω.1)

theorem one_le_shell_real {X : ℝ} (hX : 1 ≤ X) {E : Set ℕ} (hE : ∀ n : ℕ, X ≤ n → n ∈ E) :
    1 ≤ (shell X).real E := by
  have := isProbabilityMeasure_shell hX
  have h2 : (shell X).real {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X} = 1 := by
    simp [measureReal_def, shell_support hX]
  rw [← h2]
  exact measureReal_mono (fun n hn => hE n hn.1)

theorem shell_map_eq_dirac {α : Type*} [MeasurableSpace α] {X : ℝ} (hX : 1 ≤ X) (f : ℕ → α)
    (a : α) (hf : ∀ n : ℕ, X ≤ n → (n : ℝ) < 2 * X → f n = a) :
    (shell X).map f = Measure.dirac a := by
  have := isProbabilityMeasure_shell hX
  have hae : f =ᵐ[shell X] fun _ => a := by
    rw [Filter.EventuallyEq, ae_iff, shell, uniformOn_eq_zero_iff (shellSet_finite X)]
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨⟨h1, h2⟩, h3⟩ => h3 (hf n h1 h2)
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

theorem tvSup_dirac_ne {α : Type*} [MeasurableSpace α] {a b : α} (hab : a ≠ b)
    (hs : MeasurableSet {a}) : tvSup (Measure.dirac a) (Measure.dirac b) = 1 := by
  apply le_antisymm (tvSup_le_one _ _)
  have h := le_tvSup (Measure.dirac a) (Measure.dirac b) hs
  rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem (Set.mem_singleton a),
    Set.indicator_of_notMem (fun h => hab (Set.mem_singleton_iff.mp h).symm)] at h
  simpa using h

/-! #### The identity table: `τ_y(n) = ∞` for `n > y` -/

/-- For the identity map the first passage below `log X` from `N ≥ X` never happens, so the
clock coupling (iv) fails for every `a`, `b` (here with `B = 1`). -/
theorem idT_not_clockCoupling (a b : ℝ) : ¬ (Table.ClockCoupling idT) a b 1 := by
  rintro ⟨c, C, X₀, hc, hC, hX₀, h⟩
  obtain ⟨X, hXX₀, hX3, hlt⟩ := exists_large hc C X₀
  obtain ⟨Ω, _, P, N, W, hP, hN, -, hb⟩ := h X hXX₀
  refine absurd (hb.trans_lt hlt) (not_lt.mpr ?_)
  refine one_le_real_of_hasLaw_shell (by linarith) hN fun ω hω => Or.inl (tau_idT ?_)
  rw [Real.rpow_one]
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X)]

/-- The joint coupling (a) fails for the identity map. -/
theorem idT_not_jointCoupling (k : ℕ) (ν : ℝ → Measure Height) :
    ¬ (Table.JointCoupling idT) k 1 ν := by
  rintro ⟨c, C, X₀, hc, hC, hX₀, h⟩
  obtain ⟨X, hXX₀, hX3, hlt⟩ := exists_large hc C X₀
  obtain ⟨Ω, _, P, N, G, Z, hP, hN, -, -, -, hb⟩ := h X hXX₀
  refine absurd (hb.trans_lt hlt) (not_lt.mpr ?_)
  refine one_le_real_of_hasLaw_shell (by linarith) hN fun ω hω => Or.inl (tau_idT ?_)
  rw [Real.rpow_one]
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < X)]

/-- The deadline bound (c) fails for the identity map. -/
theorem idT_not_deadline (ν : ℝ → Measure Height) : ¬ (Table.Deadline idT) ν := by
  rintro ⟨A₀, C, d, hA, hC, hd, h1, -⟩
  have ht : Tendsto (fun X : ℝ => C * (X / 2) ^ (-d)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hd).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul C
  obtain ⟨X, hX3, hlt⟩ :=
    ((eventually_ge_atTop 3).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hb := h1 X (X / 2) hX3 (by linarith) (by linarith)
  refine absurd (hb.trans_lt hlt) (not_lt.mpr ?_)
  exact one_le_shell_real (by linarith) fun n hn => Or.inl (tau_idT (by linarith))

theorem v_idT : (Table.v idT) = 0 := by
  simp [Table.v, Table.mu]

theorem SigmaCov_idT (k : ℕ) : (Table.SigmaCov idT) k = 0 := by
  ext o o'
  rw [SigmaCov_apply]
  rcases o with _ | w <;> simp [Table.scaleD, v_idT]

/-- The zero process is a Brownian motion with covariance `0`, on any coordinates. -/
theorem isBrownianCov_zero' (ι : Type) [Fintype ι] :
    IsBrownianCov (fun (_ : unitInterval) (_ : Unit) => (0 : EuclideanSpace ℝ ι))
      (0 : Matrix ι ι ℝ) (Measure.dirac ()) where
  gaussian := ⟨fun I => ⟨aemeasurable_const, by
    rw [Measure.map_const]
    simp only [measure_univ, one_smul]
    infer_instance⟩⟩
  zero := Filter.Eventually.of_forall fun _ => rfl
  cont := Filter.Eventually.of_forall fun _ => continuous_const
  mean := fun _ _ => by simp
  cov := fun _ _ _ _ => by simp

/-- For the identity map the event `H_1(N) = 1` is empty for `N ≥ 2`, so the conditional
laws vanish and the path limit (d) fails (with `Φ = 1`). -/
theorem idT_not_conditionalPathLimit : ¬ (Table.ConditionalPathLimit idT) 1 1 0 := by
  intro h
  have hG := isBrownianCov_zero' (Option (Fin 0 → Fin 2))
  rw [← SigmaCov_idT 0] at hG
  have h1 := h Unit inferInstance (Measure.dirac ()) _ inferInstance hG
    (BoundedContinuousFunction.const _ 1)
  have h0 : ∀ᶠ X : ℝ in atTop, (0 : ℝ) = ∫ n, (BoundedContinuousFunction.const
      (UniformFun unitInterval (EuclideanSpace ℝ (Option (Fin 0 → Fin 2)))) (1 : ℝ))
        (UniformFun.ofFun fun t : unitInterval =>
          (Real.sqrt (Real.log X))⁻¹ • (idT).Vk 0 X n (max 1 (X ^ (1 - (t : ℝ)))))
        ∂(ProbabilityTheory.cond (shell X) ((idT).hit 1 ⁻¹' {Height.height 1})) := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hz : shell X ((idT).hit 1 ⁻¹' {Height.height 1}) = 0 := by
      rw [shell, uniformOn_eq_zero_iff (shellSet_finite X)]
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hn, -⟩, h2⟩
      rw [(idT).hit_eq_cemetery (tau_idT (by linarith))] at h2
      cases h2
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz, integral_zero_measure]
  have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr' h0) h1
  simp at h2

/-! #### The constant table: `T(n) = 1` -/

theorem oneT_T (n : ℕ) : (Table.T oneT) n = 1 := by
  simp [Table.T]

theorem oneT_tau_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : (Table.tau oneT) y n ≤ 1 := by
  have h : (((oneT).T^[1] n : ℕ) : ℝ) ≤ y := by
    simp only [Function.iterate_one, oneT_T, Nat.cast_one]; exact hy
  unfold Table.tau
  exact le_trans (iInf₂_le 1 h) (by simp)

theorem oneT_tau_ne_top {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : (Table.tau oneT) y n ≠ ⊤ :=
  ne_top_of_le_ne_top ENat.one_ne_top (oneT_tau_le hy n)

theorem oneT_tau_toNat_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : ((Table.tau oneT) y n).toNat ≤ 1 := by
  have := oneT_tau_le hy n
  exact ENat.toNat_le_of_le_natCast this

theorem oneT_hit {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : y < n) : (Table.hit oneT) y n = .height 1 := by
  have h : (oneT).tau y n = ((1 : ℕ) : ℕ∞) :=
    (oneT).tau_eq_coe (by simp only [Function.iterate_one, oneT_T, Nat.cast_one]; exact hy)
      (fun a ha => by
        rw [Nat.lt_one_iff.mp ha]; simpa using hn)
  rw [(oneT).hit_eq_some h]
  simp [oneT_T]

theorem entranceSupport_mem : Height.height 1 ∈ Table.entranceSupport 1 :=
  Or.inr ⟨1, rfl, le_rfl, by norm_num⟩

theorem entranceSupport_notMem : Height.height 2 ∉ Table.entranceSupport 1 := by
  rintro (h | ⟨i, h, -, hi⟩)
  · cases h
  · cases h; norm_num at hi

theorem measurableSet_height (s : Set Height) : MeasurableSet s :=
  MeasurableSpace.measurableSet_top

/-- For the constant map the entrance height is `1` from every start above `y`, and the family
`ν_y = δ_1` has property (b). -/
theorem oneT_isEntranceLimit : (Table.IsEntranceLimit oneT) fun _ => Measure.dirac (.height 1) := by
  refine ⟨fun y hy => ⟨inferInstance, ?_⟩, fun ε hε hε1 => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
  · rw [Measure.dirac_apply' _ (measurableSet_height _)]
    have hm : Height.height 1 ∈ Table.entranceSupport y :=
      Or.inr ⟨1, rfl, le_rfl, by exact_mod_cast hy⟩
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm) _
  · intro X hX y hy hyX
    have hyX' : y < X := lt_of_le_of_lt hyX (Real.rpow_lt_self_of_one_lt (by linarith)
      (by linarith))
    rw [shell_map_eq_dirac (by linarith) _ (.height 1) fun n hn _ => oneT_hit hy (by linarith),
      tvSup_self]
    rw [one_mul]
    exact Real.rpow_nonneg (by linarith [one_lt_log_of_three_le hX]) _

/-- The cemetery family `ν_y = δ_D` does not have property (b) for the constant map. -/
theorem oneT_not_isEntranceLimit_cemetery :
    ¬ (Table.IsEntranceLimit oneT) fun _ => Measure.dirac .cemetery := by
  rintro ⟨-, h⟩
  obtain ⟨c, C, hc, hC, h⟩ := h (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨X, -, hX3, hlt⟩ := exists_large hc C 3
  have hb := h X hX3 1 le_rfl (Real.one_le_rpow (by linarith) (by norm_num))
  rw [shell_map_eq_dirac (by linarith) _ (.height 1) fun n hn _ => oneT_hit le_rfl (by
    have : (3 : ℝ) ≤ n := hX3.trans hn
    linarith), tvSup_dirac_ne (Height.noConfusion) (measurableSet_height _)] at hb
  linarith

theorem oneT_hit_one {y : ℝ} (hy : 1 ≤ y) : (Table.hit oneT) y 1 = .height 1 := by
  rw [(oneT).hit_eq_some (s := 0) (by simpa using (oneT).tau_eq_zero (by exact_mod_cast hy))]
  rfl

theorem measurable_height {β : Type*} [MeasurableSpace β] (f : Height → β) :
    Measurable f :=
  fun _ _ => measurableSet_height _

/-- The family `ν_y = δ_1` is projective for the constant map. -/
theorem oneT_projective : (Table.Projective oneT) fun _ => Measure.dirac (.height 1) := by
  intro y z hy _
  rw [Measure.map_dirac' (measurable_height _)]
  simp [oneT_hit_one hy]

theorem dirac_cemetery_ne :
    (Measure.dirac Height.cemetery : Measure Height) ≠ Measure.dirac (.height 1) := by
  intro h
  have := congrArg (· {Height.cemetery}) h
  simp only [Measure.dirac_apply' _ (measurableSet_height _)] at this
  simp at this

/-- A family that jumps from `δ_1` to `δ_D` is not projective. -/
theorem oneT_not_projective :
    ¬ (Table.Projective oneT) fun y =>
      if y < 2 then Measure.dirac (.height 1) else Measure.dirac .cemetery := by
  intro h
  have h1 := h 1 2 le_rfl (by norm_num)
  simp only [show ¬ ((2 : ℝ) < 2) from lt_irrefl 2, show (1 : ℝ) < 2 by norm_num, ite_true,
    ite_false] at h1
  rw [Measure.map_dirac' (measurable_height _)] at h1
  exact dirac_cemetery_ne h1

/-- The deadline bounds (c) hold for the constant map: `τ_y(N) ≤ 1 < log(2X)` and
`ν_y(D) = 0`. -/
theorem oneT_deadline : (Table.Deadline oneT) fun _ => Measure.dirac (.height 1) := by
  refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun X y hX hy _ => ?_, fun y hy => ?_⟩
  · have hL : 1 < Real.log (2 * X) := one_lt_log_of_three_le (by linarith)
    refine (measureReal_mono (μ := shell X) (s₂ := ∅) ?_ (by simp)).trans ?_
    · rintro n (h | h)
      · exact oneT_tau_ne_top hy n h
      · have h1 : (((oneT).tau y n).toNat : ℝ) ≤ 1 := by exact_mod_cast oneT_tau_toNat_le hy n
        linarith
    · simp only [measureReal_empty, one_mul]
      exact Real.rpow_nonneg (by linarith) _
  · rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_height _),
      Set.indicator_of_notMem (by simp)]
    simp only [ENNReal.toReal_zero, one_mul]
    exact Real.rpow_nonneg (by linarith) _

/-! #### The ceiling-halving table: `T(n) = ⌈n/2⌉`

Here `v = log 2`, and `Σ_0 = 0` because `log q = 0`. The first passage from `n ∈ [X, 2X)` to
`y` takes `log(X/y) / log 2` steps up to an error of at most `3`. These bounds give instances in
which (iv), (a) and (d) hold. -/

theorem halfT_T (n : ℕ) : (Table.T halfT) n = (n + 1) / 2 := by
  have h : ((1 : ℕ) : ℤ) ^ (0 : ℕ) * (n : ℤ) + (![0, 1] : Fin 2 → ℤ) ((halfT).res n) =
      (n : ℤ) + ((n % 2 : ℕ) : ℤ) := by
    have h2 : (![0, 1] : Fin 2 → ℤ) ((halfT).res n) = ((n % 2 : ℕ) : ℤ) := by
      have hr : ((halfT).res n : ℕ) = n % 2 := rfl
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
      · rw [h0] at hr ⊢
        rw [show (halfT).res n = (0 : Fin 2) from Fin.ext hr]; rfl
      · rw [h0] at hr ⊢
        rw [show (halfT).res n = (1 : Fin 2) from Fin.ext hr]; rfl
    rw [h2]; simp
  unfold Table.T
  change ((((1 : ℕ) : ℤ) ^ (0 : ℕ) * (n : ℤ) + (![0, 1] : Fin 2 → ℤ) ((halfT).res n)) /
    ((2 : ℕ) : ℤ)).toNat = (n + 1) / 2
  rw [h]
  omega

theorem halfT_iter_le (a n m : ℕ) : (Table.T halfT)^[a] n ≤ m ↔ n ≤ m * 2 ^ a := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, ih, halfT_T, pow_succ, ← mul_assoc]
    omega

/-- The first passage of the halving map is finite, and its value is characterized by powers
of `2`. -/
theorem halfT_tau {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : ∃ s : ℕ, (Table.tau halfT) y n = s ∧
    n ≤ ⌊y⌋₊ * 2 ^ s ∧ ∀ a < s, ⌊y⌋₊ * 2 ^ a < n := by
  have hF : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hex : ∃ s : ℕ, n ≤ ⌊y⌋₊ * 2 ^ s :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hF)⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun a ha => not_le.mp (Nat.find_min hex ha)⟩
  refine (halfT).tau_eq_coe ?_ fun a ha => ?_
  · rw [← Nat.le_floor_iff (by linarith), halfT_iter_le]
    exact Nat.find_spec hex
  · rw [← Nat.floor_lt (by linarith), ← not_le, halfT_iter_le]
    exact Nat.find_min hex ha

theorem halfT_tau_ne_top {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : (Table.tau halfT) y n ≠ ⊤ := by
  obtain ⟨s, hs, -⟩ := halfT_tau hy n
  rw [hs]; exact ENat.natCast_ne_top s

theorem v_halfT : (Table.v halfT) = Real.log 2 := by
  simp [Table.v]

theorem sigma_halfT : (Table.sigma halfT) = 0 := by
  simp [Table.sigma]

/-- The clock error bound on concrete data: for `1 ≤ y ≤ X` and `n ∈ [X, 2X)` the passage
time differs from `log(X/y)/v` by at most `3`. -/
theorem halfT_clock_error {X y : ℝ} (hy : 1 ≤ y) (hyX : y ≤ X) {n : ℕ} (hn : X ≤ n)
    (hn2 : (n : ℝ) < 2 * X) :
    |(((Table.tau halfT) y n).toNat : ℝ) - Real.log (X / y) / (Table.v halfT)| ≤ 3 := by
  obtain ⟨s, hs, h1, h2⟩ := halfT_tau hy n
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := by linarith
  have hX0 : 0 < X := by linarith
  have hF1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  have hF2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hF3 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
  rw [hs, ENat.toNat_natCast, v_halfT]
  have h1' : (n : ℝ) ≤ ⌊y⌋₊ * 2 ^ s := by exact_mod_cast h1
  rcases s with _ | s
  · have : y = X := by
      rw [pow_zero, mul_one] at h1'
      linarith
    rw [this, div_self hX0.ne']; simp
  · have h2' : (⌊y⌋₊ : ℝ) * 2 ^ s < n := by exact_mod_cast h2 s (Nat.lt_succ_self s)
    have hp : (0 : ℝ) < 2 ^ s := by positivity
    have hlow : Real.log (X / y) ≤ ((s + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hy0]
      have := mul_le_mul_of_nonneg_right hF1 (by positivity : (0 : ℝ) ≤ 2 ^ (s + 1))
      linarith
    have hupp : (s : ℝ) * Real.log 2 ≤ 2 * Real.log 2 + Real.log (X / y) := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log hp
      rw [mul_div_assoc', le_div_iff₀ hy0]
      have : y * 2 ^ s ≤ (2 * ⌊y⌋₊) * 2 ^ s := mul_le_mul_of_nonneg_right (by linarith) hp.le
      nlinarith
    push_cast at hlow ⊢
    have e : (s : ℝ) + 1 - Real.log (X / y) / Real.log 2 =
        (((s : ℝ) + 1) * Real.log 2 - Real.log (X / y)) / Real.log 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl, abs_of_nonneg (by linarith)]
    linarith

theorem halfT_hit_one {n : ℕ} (hn : 0 < n) : (Table.hit halfT) 1 n = .height 1 := by
  obtain ⟨s, hs, h1, -⟩ := halfT_tau le_rfl n
  rw [(halfT).hit_eq_some hs]
  rw [Nat.floor_one, ← halfT_iter_le] at h1
  have h0 : ¬ (halfT).T^[s] n ≤ 0 := by rw [halfT_iter_le]; omega
  congr 1
  omega

theorem SigmaCov_halfT : (Table.SigmaCov halfT) 0 = 0 := by
  ext o o'
  rw [SigmaCov_apply]
  rcases o with _ | w
  · simp [Table.scaleD]
  · simp [(Gamma_zero_some _ o' w).1]

theorem wordCount_zero (F : Table) (y : ℝ) (x : ℕ) (w : Fin 0 → Fin F.p) :
    F.wordCount 0 y x w = (F.tau y x).toNat + 1 := by
  unfold Table.wordCount
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro a ha
  exact ⟨by have := Finset.mem_range.mp ha; omega, fun i => i.elim0⟩

/-- For the halving map the vector `V_0(n, y)` is bounded by `4`. -/
theorem halfT_Vk_norm {X y : ℝ} (hy : 1 ≤ y) (hyX : y ≤ X) {n : ℕ} (hn : X ≤ n)
    (hn2 : (n : ℝ) < 2 * X) : ‖(Table.Vk halfT) 0 X n y‖ ≤ 4 := by
  have h := halfT_clock_error hy hyX hn hn2
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fintype.sum_option]
  have h1 : (halfT).Vk 0 X n y none =
      (((halfT).tau y n).toNat : ℝ) - Real.log (X / y) / (halfT).v := rfl
  have h2 : ∀ w : Fin 0 → Fin 2, (halfT).Vk 0 X n y (some w) = 1 := by
    intro w
    change (((halfT).wordCount 0 y n w : ℕ) : ℝ) - ((2 : ℕ) ^ 0 : ℝ)⁻¹ * _ = 1
    rw [wordCount_zero]; simp
  have h3 : ∑ w : Fin 0 → Fin 2, ‖(halfT).Vk 0 X n y (some w)‖ ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun w _ => by rw [h2 w]]
    simp
  rw [h3, h1, Real.norm_eq_abs]
  nlinarith [abs_nonneg ((((halfT).tau y n).toNat : ℝ) - Real.log (X / y) / (halfT).v)]

theorem shell_ae {X : ℝ} (hX : 1 ≤ X) :
    ∀ᵐ n : ℕ ∂(shell X), X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X := by
  have := isProbabilityMeasure_shell hX
  exact (mem_ae_iff_prob_eq_one (Set.to_countable _).measurableSet).mpr (shell_support hX)


/-- The clock along the threshold `max{1, X^{1-t}}`, `0 ≤ t ≤ 1`, follows the drift
`(1/v) t log X` up to an error of at most `3`, for every `X ≥ 3` and every `n ∈ [X, 2X)`. -/
theorem halfT_drift_error {X t : ℝ} (hX : 3 ≤ X) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ}
    (hn : X ≤ n) (hn2 : (n : ℝ) < 2 * X) :
    |(((Table.tau halfT) (max 1 (X ^ (1 - t))) n).toNat : ℝ) - 1 / (Table.v halfT) * t * Real.log X| ≤ 3 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨h1, h2⟩ := threshold_mem (by linarith : 1 ≤ X) ht0
  have h := halfT_clock_error h1 h2 hn hn2
  have e : Real.log (X / max 1 (X ^ (1 - t))) = t * Real.log X := by
    rw [max_eq_right (Real.one_le_rpow (by linarith) (by linarith)),
      Real.log_div hX0.ne' (by positivity), Real.log_rpow hX0]
    ring
  rw [e] at h
  rwa [show 1 / (halfT).v * t * Real.log X = t * Real.log X / (halfT).v by ring]

/-- The laws of a uniform `N` in the shell and of a standard Brownian motion can be realized on
one probability space. -/
theorem exists_shell_brownian
    {X : ℝ} (hX : 1 ≤ X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw N (shell X) P ∧ IsBrownianReal W P := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := Table.standard_brownian_exists
  have := isProbabilityMeasure_shell hX
  have hP : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure
  have hsnd : MeasurePreserving (Prod.snd : ℕ × Ω → Ω) ((shell X).prod P) P :=
    measurePreserving_snd
  refine ⟨ℕ × Ω, inferInstance, (shell X).prod P, Prod.fst, fun t ω => W t ω.2, inferInstance,
    measurePreserving_fst.hasLaw, ⟨⟨fun I => ?_⟩, ?_⟩⟩
  · exact (hW.hasLaw I).comp hsnd.hasLaw
  · exact hsnd.quasiMeasurePreserving.ae hW.cont

/-- The clock coupling holds for the halving map at `B = 0` with `a = 1/v` and `b = σ/v^{3/2}`
(which is `0` here). The clock estimate is `halfT_drift_error`. -/
theorem halfT_clockCoupling :
    (Table.ClockCoupling halfT) (1 / (Table.v halfT)) ((Table.sigma halfT) / (Table.v halfT) ^ ((3 : ℝ) / 2)) 0 := by
  refine ⟨1 / 4, 1, Real.exp 256, by norm_num, one_pos, three_le_exp, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := three_le_exp.trans hX
  have hX0 : 0 < X := by linarith
  have hL : 256 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr hX
  obtain ⟨Ω, mΩ, P, N, W, hP, hN, hW⟩ := exists_shell_brownian (by linarith : 1 ≤ X)
  refine ⟨Ω, mΩ, P, N, W, hP, hN, hW, ?_⟩
  have hae : ∀ᵐ ω ∂P, X ≤ N ω ∧ (N ω : ℝ) < 2 * X := by
    have h := shell_ae (by linarith : 1 ≤ X)
    rw [← hN.map_eq] at h
    exact ae_of_ae_map hN.aemeasurable h
  have h0 : P.real {ω | (halfT).tau (Real.log X ^ (0 : ℝ)) (N ω) = ⊤ ∨
      ∃ t : ℝ≥0, t ≤ 1 ∧ Real.log X ^ ((1 : ℝ) / 2 - 1 / 4) <
        |(((halfT).tau (max (Real.log X ^ (0 : ℝ)) (X ^ (1 - (t : ℝ)))) (N ω)).toNat : ℝ) -
          1 / (halfT).v * t * Real.log X - (halfT).sigma / (halfT).v ^ ((3 : ℝ) / 2) *
            Real.sqrt (Real.log X) * W t ω|} = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
    filter_upwards [hae] with ω hω
    rw [Real.rpow_zero]
    rintro (h | ⟨t, ht, h⟩)
    · exact halfT_tau_ne_top le_rfl _ h
    · have hd := halfT_drift_error hX3 t.2 (by exact_mod_cast ht) hω.1 hω.2
      rw [sigma_halfT, zero_div, zero_mul, zero_mul, sub_zero] at h
      exact absurd (h.trans_le hd) (not_lt.mpr ((by norm_num : (3 : ℝ) ≤ 4).trans
        (four_le_rpow hL)))
  rw [h0]
  positivity

/-- The process `0` is a Brownian motion of covariance `0` on every probability space. -/
theorem isBrownianCov_zero_of {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ι : Type) [Fintype ι] :
    IsBrownianCov (fun (_ : unitInterval) (_ : Ω) => (0 : EuclideanSpace ℝ ι))
      (0 : Matrix ι ι ℝ) P where
  gaussian := ⟨fun I => ⟨aemeasurable_const, by
    rw [Measure.map_const]
    simp only [measure_univ, one_smul]
    infer_instance⟩⟩
  zero := Filter.Eventually.of_forall fun _ => rfl
  cont := Filter.Eventually.of_forall fun _ => continuous_const
  mean := fun _ _ => by simp
  cov := fun _ _ _ _ => by simp

/-- Property (a) holds for the halving map at `k = 0`, `B = 0` and `ν_y = δ_1`: the coupling is
`N` uniform in the shell, `G = 0` and `Z = 1`. -/
theorem halfT_jointCoupling :
    (Table.JointCoupling halfT) 0 0 (fun _ => Measure.dirac (.height 1)) := by
  refine ⟨1 / 4, 1, Real.exp 256, by norm_num, one_pos, three_le_exp, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := three_le_exp.trans hX
  have hX0 : 0 < X := by linarith
  have hL : 256 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr hX
  have := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  refine ⟨ℕ, inferInstance, shell X, id, fun _ _ => 0, fun _ => .height 1, inferInstance,
    HasLaw.id, ?_, ⟨aemeasurable_const, by rw [Measure.map_const]; simp⟩,
    indepFun_const_left _ _, ?_⟩
  · rw [SigmaCov_halfT]
    exact isBrownianCov_zero_of (shell X) _
  have h0 : (shell X).real {n | (halfT).tau (Real.log X ^ (0 : ℝ)) (id n) = ⊤ ∨
      (halfT).hit (Real.log X ^ (0 : ℝ)) (id n) ≠ .height 1 ∨
      ∃ t : unitInterval, Real.log X ^ ((1 : ℝ) / 2 - 1 / 4) <
        ‖(halfT).Vk 0 X (id n) (max (Real.log X ^ (0 : ℝ)) (X ^ (1 - (t : ℝ)))) -
          Real.sqrt (Real.log X) •
            (0 : EuclideanSpace ℝ (Option (Fin 0 → Fin (halfT).p)))‖} = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
    filter_upwards [shell_ae (by linarith : 1 ≤ X)] with n hn
    rw [Real.rpow_zero]
    rintro (h | h | ⟨t, h⟩)
    · exact halfT_tau_ne_top le_rfl _ h
    · refine h (halfT_hit_one ?_)
      have : (0 : ℝ) < n := by linarith [hn.1]
      exact_mod_cast this
    · obtain ⟨h1, h2⟩ := threshold_mem (by linarith : 1 ≤ X) t.2.1
      rw [smul_zero, sub_zero] at h
      exact absurd (h.trans_le (halfT_Vk_norm h1 h2 hn.1 hn.2)) (not_lt.mpr (four_le_rpow hL))
  rw [h0]
  positivity

/-- A Brownian motion on `[0, 1]` of covariance `0` vanishes almost surely. -/
theorem isBrownianCov_zero_ae {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {G : unitInterval → Ω → EuclideanSpace ℝ ι} (hG : IsBrownianCov G 0 P) :
    ∀ᵐ ω ∂P, ∀ t, G t ω = 0 := by
  have h1 : ∀ t : unitInterval, ∀ i : ι, ∀ᵐ ω ∂P, G t ω i = 0 := by
    intro t i
    have hL2 : MemLp (G t) 2 P := (hG.gaussian.hasGaussianLaw_eval t).memLp_two
    have hi : MemLp (fun ω => G t ω i) 2 P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hL2
    have h0 : ∫ ω, G t ω i * G t ω i ∂P = 0 := by
      rw [hG.cov]; simp
    have hint : Integrable (fun ω => G t ω i * G t ω i) P := by
      simpa [pow_two] using hi.integrable_sq
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hint).mp h0
    filter_upwards [h2] with ω hω
    exact mul_self_eq_zero.mp hω
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have h2 : ∀ᵐ ω ∂P, ∀ t ∈ D, G t ω = 0 := by
    rw [ae_ball_iff hDc]
    intro t _
    filter_upwards [ae_all_iff.mpr (h1 t)] with ω hω
    ext i
    exact hω i
  filter_upwards [h2, hG.cont] with ω hω hc t
  exact congrFun (Continuous.ext_on hDd hc continuous_const hω) t

/-- For the halving map the event `H_1(N) = 1` has probability `1` for every `X ≥ 1`. -/
theorem halfT_hit_event {X : ℝ} (hX : 1 ≤ X) :
    shell X ((Table.hit halfT) 1 ⁻¹' {Height.height 1}) = 1 := by
  have := isProbabilityMeasure_shell hX
  refine (mem_ae_iff_prob_eq_one (Set.to_countable _).measurableSet).mp ?_
  filter_upwards [shell_ae hX] with n hn
  have : (0 : ℝ) < n := by linarith [hn.1]
  exact halfT_hit_one (by exact_mod_cast this)

/-- Property (d) holds for the halving map at `y = i = 1` and `k = 0`. The conditioning event
has probability `1` by `halfT_hit_event`, and the limit is the process `0`. -/
theorem halfT_conditionalPathLimit : (Table.ConditionalPathLimit halfT) 1 1 0 := by
  intro Ω mΩ P G hP hG Φ
  rw [SigmaCov_halfT] at hG
  have hR : ∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P = Φ (UniformFun.ofFun fun _ => 0) := by
    rw [integral_congr_ae (g := fun _ => Φ (UniformFun.ofFun fun _ => 0))]
    · simp
    · filter_upwards [isBrownianCov_zero_ae hG] with ω hω
      simp only [hω]
  rw [hR, Metric.tendsto_atTop]
  intro ε hε
  have hΦ : ∀ᶠ f in 𝓝 (UniformFun.ofFun fun _ : unitInterval =>
      (0 : EuclideanSpace ℝ (Option (Fin 0 → Fin (halfT).p)))),
      dist (Φ f) (Φ (UniformFun.ofFun fun _ => 0)) < ε / 2 :=
    Φ.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := ((UniformFun.hasBasis_nhds_of_basis _ _ _
    Metric.uniformity_basis_dist).eventually_iff).mp hΦ
  have hlim : Tendsto (fun X : ℝ => (Real.sqrt (Real.log X))⁻¹ * 4) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp
      Real.tendsto_log_atTop).inv_tendsto_atTop).mul_const (4 : ℝ)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨max X₁ 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hs := isProbabilityMeasure_shell hX1
  have hE := halfT_hit_event hX1
  have hc : IsProbabilityMeasure
      (ProbabilityTheory.cond (shell X) ((halfT).hit 1 ⁻¹' {Height.height 1})) :=
    cond_isProbabilityMeasure (by rw [hE]; exact one_ne_zero)
  have hae : ∀ᵐ n ∂(ProbabilityTheory.cond (shell X) ((halfT).hit 1 ⁻¹' {Height.height 1})),
      ‖Φ (UniformFun.ofFun fun t : unitInterval =>
        (Real.sqrt (Real.log X))⁻¹ • (halfT).Vk 0 X n (max 1 (X ^ (1 - (t : ℝ))))) -
          Φ (UniformFun.ofFun fun _ => 0)‖ ≤ ε / 2 := by
    filter_upwards [cond_absolutelyContinuous.ae_le (shell_ae hX1)] with n hn
    rw [← dist_eq_norm]
    refine (hball ?_).le
    intro t
    obtain ⟨h1, h2⟩ := threshold_mem hX1 t.2.1
    change dist (0 : EuclideanSpace ℝ (Option (Fin 0 → Fin (halfT).p)))
      ((Real.sqrt (Real.log X))⁻¹ • (halfT).Vk 0 X n (max 1 (X ^ (1 - (t : ℝ))))) < δ
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (halfT_Vk_norm h1 h2 hn.1 hn.2) (by positivity)).trans_lt
      (hX₁ X ((le_max_left _ _).trans hX))
  have hint : Integrable (fun n => Φ (UniformFun.ofFun fun t : unitInterval =>
      (Real.sqrt (Real.log X))⁻¹ • (halfT).Vk 0 X n (max 1 (X ^ (1 - (t : ℝ))))))
      (ProbabilityTheory.cond (shell X) ((halfT).hit 1 ⁻¹' {Height.height 1})) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖Φ‖
      (Eventually.of_forall fun n => Φ.norm_coe_le_norm _)
  have key := norm_integral_le_of_norm_le_const hae
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    mul_one] at key
  rw [dist_eq_norm]
  linarith

end EquivalenceAbsoluteContinuityDigitErasureBrownian.Sanity
