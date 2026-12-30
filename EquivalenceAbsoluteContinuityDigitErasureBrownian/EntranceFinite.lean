/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Entrance
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Coding

/-!
# Finite support and construction of an entrance law from Cauchy masses
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- The possible landings include the cemetery even at integral barriers. -/
theorem finite_entranceSupport (y : ℝ) : (entranceSupport y).Finite := by
  refine ((Set.finite_Iic ⌊y⌋₊).image Height.height |>.insert Height.cemetery).subset ?_
  rintro x (rfl | ⟨i,rfl,_,hi⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨i,Nat.le_floor hi,rfl⟩

/-- Positivity at every iterate excludes zero from the possible finite hits. -/
theorem hit_mem_support (hF : F.Admissible) (y : ℝ) {x : ℕ} (hx : 0 < x) :
    F.hit y x ∈ entranceSupport y := by
  classical
  by_cases h : ∃ i : ℕ, ((F.T^[i] x : ℕ) : ℝ) ≤ y
  · have ht : F.tau y x = (Nat.find h : ℕ) :=
      F.tau_eq_coe (Nat.find_spec h) fun _ hi => lt_of_not_ge (Nat.find_min h hi)
    exact Or.inr ⟨_, F.hit_eq_some ht, F.iterate_T_pos hF hx _, Nat.find_spec h⟩
  · exact Or.inl (F.hit_eq_cemetery (F.tau_eq_top fun i =>
      lt_of_not_ge fun hi => h ⟨i,hi⟩))

/-- Pass from positive starts to the shell distribution. -/
theorem shell_hit_support (hF : F.Admissible) (y : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ((shell X).map (F.hit y)) (entranceSupport y)ᶜ = 0 := by
  have := isProbabilityMeasure_shell hX
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSpace.measurableSet_top]
  have h : {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X} ∈ ae (shell X) :=
    (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mpr (shell_support hX)
  apply measure_mono_null _ (mem_ae_iff.mp h)
  intro x hx hmem
  exact hx (F.hit_mem_support hF y (by exact_mod_cast (zero_lt_one.trans_le (hX.trans hmem.1) : (0:ℝ) < x)))

/-- On finite support, the masses on all events are finite sums of singleton masses. -/
theorem height_real_sum (μ : Measure Height) [IsProbabilityMeasure μ] {S : Finset Height}
    (hμ : μ (S : Set Height)ᶜ = 0) (s : Set Height) [DecidablePred (· ∈ s)] :
    μ.real s = ∑ x ∈ S with x ∈ s, μ.real {x} := by
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [sum_measureReal_singleton, Measure.real, Measure.real]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have h : (S : Set Height) ∈ ae μ := mem_ae_iff.mpr hμ
  filter_upwards [h] with x hx
  exact propext (by simp [show x ∈ S from hx])

/-- Construct a probability limit on finite support using completeness of the real line
on each singleton. The exceptional initial part of the source range is irrelevant. -/
theorem height_limit {S : Finset Height} {μ : ℝ → Measure Height}
    (hs : ∀ᶠ X in atTop, IsProbabilityMeasure (μ X) ∧ μ X (S : Set Height)ᶜ = 0)
    (hc : ∀ x : Height, CauchySeq fun X => (μ X).real {x}) :
    ∃ ν : Measure Height, IsProbabilityMeasure ν ∧ ν (S : Set Height)ᶜ = 0 ∧
      ∀ s : Set Height, Tendsto (fun X => (μ X).real s) atTop (𝓝 (ν.real s)) := by
  classical
  choose w hw using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hw0 (x : Height) : 0 ≤ w x := ge_of_tendsto (hw x)
    (Eventually.of_forall fun _ => measureReal_nonneg)
  let ν := ∑ x ∈ S, ENNReal.ofReal (w x) • Measure.dirac x
  have hν (s : Set Height) : ν s = ∑ x ∈ S with x ∈ s, ENNReal.ofReal (w x) := by
    unfold ν
    rw [Measure.finsetSum_apply, Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]
    by_cases hi : i ∈ s <;> simp [hi]
  have hl (s : Set Height) : Tendsto (fun X => (μ X).real s) atTop (𝓝 (ν.real s)) := by
    rw [Measure.real, hν, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (hw0 _)]
    refine (tendsto_finsetSum _ (fun x _ => hw x)).congr' ?_
    filter_upwards [hs] with X hX
    have := hX.1
    exact (height_real_sum _ hX.2 _).symm
  refine ⟨ν, ⟨?_⟩, ?_, hl⟩
  · have hr : ν.real Set.univ = 1 := tendsto_nhds_unique (hl _)
      (tendsto_const_nhds.congr' (hs.mono fun X hX => by
        have := hX.1
        exact probReal_univ.symm))
    have hf : ν Set.univ ≠ ⊤ := by
      rw [hν]
      exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
    simpa [Measure.real, ENNReal.ofReal_toReal hf] using congrArg ENNReal.ofReal hr
  · rw [hν]
    rw [Finset.sum_filter]
    exact sum_eq_zero fun x hx => ite_eq_right (fun h => h hx)


end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
