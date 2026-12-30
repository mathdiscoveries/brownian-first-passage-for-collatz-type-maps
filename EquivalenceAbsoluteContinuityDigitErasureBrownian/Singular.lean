/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Elementary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The law of `B_∞`: measurability, and singularity for `v < 0`

* `ℤ_q` is pseudo-metrizable, `B_n` is measurable and, for an admissible table, `B_∞` is almost everywhere measurable,
  so `Table.offsetLaw` is a probability measure (`Table.isProbabilityMeasure_offsetLaw`).
* For `q > 0`, a cylinder `{u ≡ c mod q^S}` has Haar measure at most `q^{-S}` (`haar_cylinder_le`).
* Lemma 8(b) of the written proof: for an admissible table with `v < 0`, the law of `B_∞` is singular with respect to
  Haar probability (`Table.offsetLaw_mutuallySingular_of_drift_neg`), and hence absolute
  continuity forces `v > 0` (`Table.drift_pos_of_absolutelyContinuous`).
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section QAdicMeasure

variable {q : ℕ}

/-- `ℤ_q` is pseudo-metrizable: its topology is induced from a countable product of discrete
spaces. -/
instance instPseudoMetrizableSpaceQAdic : TopologicalSpace.PseudoMetrizableSpace (QAdic q) := by
  let _ : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  exact Topology.IsInducing.pseudoMetrizableSpace
    (f := fun x : QAdic q => fun n : ℕ => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x)
    ⟨rfl⟩

/-- Agreement at a level implies agreement at every lower level. -/
theorem eval_eq_of_le {x y : QAdic q} {m S : ℕ} (hm : m ≤ S)
    (h : AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ S x =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ S y) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m x =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m y := by
  have hx := AdicCompletion.transitionMap_comp_eval_apply (Ideal.span {(q : ℤ)}) ℤ hm
    (x : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ)
  have hy := AdicCompletion.transitionMap_comp_eval_apply (Ideal.span {(q : ℤ)}) ℤ hm
    (y : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ)
  change (x : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ).val m =
    (y : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ).val m
  rw [← hx, ← hy]
  exact congrArg _ h

theorem digit_eq_of_eval_eq {x y : QAdic q} {i : ℕ}
    (h : AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ (i + 1) x =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ (i + 1) y) :
    digit q x i = digit q y i := by
  unfold digit
  rw [h]

/-- A cylinder `{u : u ≡ c mod q^S}` has Haar measure at most `q^{-S}`. -/
theorem haar_cylinder_le (hq : 0 < q) (S : ℕ)
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ S • ⊤ : Submodule ℤ ℤ)) :
    haar q {u | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ S u = c} ≤
      ((q : ℝ≥0∞) ^ S)⁻¹ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  unfold haar
  rw [Measure.map_apply measurable_fromDigits_fin (measurableSet_eval_eq S c)]
  set A := (fun a : ℕ → Fin q => fromDigits q fun i => (a i : ℕ)) ⁻¹'
    {u | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ S u = c}
  rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · rw [hA, measure_empty]; exact zero_le
  have hsub : A ⊆ Set.pi (Finset.range S : Set ℕ) fun i => {a₀ i} := by
    intro a ha i hi
    have hi' : i + 1 ≤ S := Finset.mem_range.mp hi
    have he := eval_eq_of_le hi' (ha.trans ha₀.symm)
    have hd := digit_eq_of_eval_eq he
    rw [digit_fromDigits _ (fun j => (a j).2), digit_fromDigits _ (fun j => (a₀ j).2)] at hd
    exact Fin.ext hd
  refine (measure_mono hsub).trans (le_of_eq ?_)
  unfold digitsLaw
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin q)))
    (s := Finset.range S) (t := fun i => {a₀ i}) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]

end QAdicMeasure

namespace Table

/-- The word `w` of length `n`, extended by the letter `0`. -/
def extendWord (F : Table) {n : ℕ} (w : Fin n → Fin F.p) : ℕ → Fin F.p :=
  fun i => if h : i < n then w ⟨i, h⟩ else ⟨0, by have := F.hp; omega⟩

theorem extendWord_restrict (F : Table) {n : ℕ} (J : ℕ → Fin F.p) :
    ∀ i < n, F.extendWord (fun i : Fin n => J i) i = J i := by
  intro i hi
  simp [extendWord, hi]

theorem expSum_congr (F : Table) {n : ℕ} {J J' : ℕ → Fin F.p} (h : ∀ i < n, J i = J' i) :
    ∀ m ≤ n, F.expSum m J = F.expSum m J' := by
  intro m hm
  unfold expSum
  exact Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.mp hi; omega)]

/-- `B_n` depends only on the first `n` letters. -/
theorem offset_congr (F : Table) {n : ℕ} {J J' : ℕ → Fin F.p} (h : ∀ i < n, J i = J' i) :
    F.offset n J = F.offset n J' := by
  unfold offset
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [F.expSum_congr h i hi'.le, h i hi']

theorem measurable_offset (F : Table) (n : ℕ) : Measurable fun J => F.offset n J := by
  have : (fun J => F.offset n J) =
      (fun w : Fin n → Fin F.p => F.offset n (F.extendWord w)) ∘ (fun J (i : Fin n) => J i) :=
    funext fun J => F.offset_congr fun i hi => (F.extendWord_restrict J i hi).symm
  rw [this]
  exact (measurable_of_finite _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

theorem aemeasurable_offsetLimit (F : Table) (hF : F.Admissible) :
    AEMeasurable F.offsetLimit F.letters :=
  aemeasurable_of_tendsto_metrizable_ae' (fun n => (F.measurable_offset n).aemeasurable)
    (F.offset_tendsto_ae hF)

theorem isProbabilityMeasure_offsetLaw (F : Table) (hF : F.Admissible) :
    IsProbabilityMeasure F.offsetLaw :=
  (Measure.isProbabilityMeasure_map_iff (F.aemeasurable_offsetLimit hF)).mpr inferInstance

/-- `B_∞ ≡ B_n (mod q^{S_n})` almost surely. -/
theorem eval_offsetLimit (F : Table) {J : ℕ → Fin F.p}
    (hJ : Tendsto (fun n => F.offset n J) atTop (𝓝 (F.offsetLimit J))) (n : ℕ) :
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offsetLimit J) =
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n J) (F.offset n J) := by
  obtain ⟨n', hn'⟩ := (((tendsto_nhds_iff _ _).mp hJ (F.expSum n J)).and
    (eventually_ge_atTop n)).exists
  rw [← hn'.1]
  exact F.eval_offset_eq J le_rfl hn'.2

/-- The union of the cylinders `B_n + q^{S_n} ℤ_q` over the words of length `n` with
`S_n ≥ κ n` (the sets `Σ_n` of Lemma 8(b)). -/
def bigCylinders (F : Table) (κ : ℝ) (n : ℕ) : Set (QAdic F.q) :=
  ⋃ w : Fin n → Fin F.p, {u | κ * n ≤ (F.expSum n (F.extendWord w) : ℝ) ∧
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n (F.extendWord w)) u =
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n (F.extendWord w))
        (F.offset n (F.extendWord w))}

theorem measurableSet_bigCylinders (F : Table) (κ : ℝ) (n : ℕ) :
    MeasurableSet (F.bigCylinders κ n) := by
  refine MeasurableSet.iUnion fun w => ?_
  by_cases hk : κ * n ≤ (F.expSum n (F.extendWord w) : ℝ)
  · simp only [hk, true_and]
    exact measurableSet_eval_eq _ _
  · simp only [hk, false_and, Set.ofPred_false, MeasurableSet.empty]

theorem haar_bigCylinders_le (F : Table) (hF : F.Admissible) (κ : ℝ) (n : ℕ) :
    haar F.q (F.bigCylinders κ n) ≤
      ENNReal.ofReal (((F.p : ℝ) * (F.q : ℝ) ^ (-κ)) ^ n) := by
  have hq1 : (1 : ℝ) ≤ F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 1 ≤ F.q)
  have hq0 : (0 : ℝ) < F.q := by linarith
  have hw : ∀ w : Fin n → Fin F.p,
      haar F.q {u | κ * n ≤ (F.expSum n (F.extendWord w) : ℝ) ∧
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n (F.extendWord w)) u =
        AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ (F.expSum n (F.extendWord w))
          (F.offset n (F.extendWord w))} ≤ ENNReal.ofReal ((F.q : ℝ) ^ (-(κ * n))) := by
    intro w
    by_cases hk : κ * n ≤ (F.expSum n (F.extendWord w) : ℝ)
    · simp only [hk, true_and]
      refine (haar_cylinder_le (by have := hF.two_le_q; omega) _ _).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_inv_of_pos
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    · simp only [hk, false_and, Set.ofPred_false, measure_empty]
      exact zero_le
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun w _ => hw w).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  rw [mul_pow, ← Real.rpow_natCast ((F.q : ℝ) ^ (-κ)), ← Real.rpow_mul hq0.le]
  push_cast
  ring_nf

/-- Lemma 8(b): if `v < 0`, the law of `B_∞` is singular with respect to the Haar probability. -/
theorem offsetLaw_mutuallySingular_of_drift_neg (F : Table) (hF : F.Admissible)
    (hv : F.v < 0) : F.offsetLaw ⟂ₘ haar F.q := by
  have hlq := F.log_q_pos hF
  have hq0 : (0 : ℝ) < F.q := by have := hF.two_le_q; exact_mod_cast (by omega : 0 < F.q)
  have hp0 := F.p_pos_real
  set κ : ℝ := (Real.log F.p / Real.log F.q + F.mu) / 2 with hκ
  have hv' : Real.log F.p / Real.log F.q < F.mu := by
    rw [div_lt_iff₀ hlq]; unfold Table.v at hv; linarith
  have hκμ : κ < F.mu := by rw [hκ]; linarith
  have hκp : Real.log F.p < κ * Real.log F.q := by
    have : Real.log F.p / Real.log F.q < κ := by rw [hκ]; linarith
    rwa [div_lt_iff₀ hlq] at this
  -- the ratio `p q^{-κ}` is `< 1`
  set r : ℝ := (F.p : ℝ) * (F.q : ℝ) ^ (-κ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    rw [← Real.exp_log hp0, ← Real.exp_log (Real.rpow_pos_of_pos hq0 κ), Real.exp_lt_exp,
      Real.log_rpow hq0]
    exact hκp
  -- Borel–Cantelli for the Haar probability
  have hsum : ∑' n, haar F.q (F.bigCylinders κ n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => F.haar_bigCylinders_le hF κ n)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr0 n)
      (summable_geometric_of_lt_one hr0 hr1)]
    exact ENNReal.ofReal_ne_top
  have hBC := measure_limsup_atTop_eq_zero hsum
  -- almost surely `B_∞` lies in `Σ_n` for all large `n`
  have hae : ∀ᵐ J ∂F.letters, F.offsetLimit J ∈ limsup (F.bigCylinders κ) atTop := by
    filter_upwards [F.expSum_div_tendsto_ae, F.offset_tendsto_ae hF] with J hS hB
    rw [Filter.mem_limsup_iff_frequently_mem]
    refine Eventually.frequently ?_
    filter_upwards [hS.eventually (eventually_gt_nhds hκμ), eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hagree := F.extendWord_restrict (n := n) J
    refine Set.mem_iUnion.mpr ⟨fun i : Fin n => J i, ?_⟩
    rw [Set.mem_ofPred_eq, F.expSum_congr hagree n le_rfl, F.offset_congr hagree]
    refine ⟨?_, F.eval_offsetLimit hB n⟩
    have := (lt_div_iff₀ hn0').mp hn
    linarith
  refine ⟨(limsup (F.bigCylinders κ) atTop)ᶜ,
    (MeasurableSet.measurableSet_limsup (F.measurableSet_bigCylinders κ)).compl, ?_,
    by rw [compl_compl]; exact hBC⟩
  unfold offsetLaw
  rw [Measure.map_apply_of_aemeasurable (F.aemeasurable_offsetLimit hF)
    (MeasurableSet.measurableSet_limsup (F.measurableSet_bigCylinders κ)).compl]
  exact measure_eq_zero_iff_ae_notMem.mpr (by
    filter_upwards [hae] with J hJ
    simpa using hJ)

/-- (ii) ⇒ (i): absolute continuity of the law of `B_∞` forces `v > 0`. -/
theorem drift_pos_of_absolutelyContinuous (F : Table) (hF : F.Admissible)
    (h : F.offsetLaw ≪ haar F.q) : 0 < F.v := by
  rcases lt_trichotomy F.v 0 with hv | hv | hv
  · have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h
      (F.offsetLaw_mutuallySingular_of_drift_neg hF hv)
    have := F.isProbabilityMeasure_offsetLaw hF
    have h1 : F.offsetLaw Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  · exact absurd hv (F.drift_ne_zero hF)
  · exact hv

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
