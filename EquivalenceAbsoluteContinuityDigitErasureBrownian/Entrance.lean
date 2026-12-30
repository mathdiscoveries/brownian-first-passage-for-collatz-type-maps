/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Composition, uniqueness and projectivity of entrance laws
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Composition at two barriers, with the cemetery propagated through the second hit. -/
theorem hit_comp {y z : ℝ} (hyz : y ≤ z) (x : ℕ) :
    (match F.hit z x with
      | .cemetery => Height.cemetery
      | .height i => F.hit y i) = F.hit y x := by
  classical
  by_cases hz : ∃ a : ℕ, ((F.T^[a] x : ℕ) : ℝ) ≤ z
  · let b := Nat.find hz
    have hb : F.tau z x = b := F.tau_eq_coe (Nat.find_spec hz)
      (fun _ hi => lt_of_not_ge (Nat.find_min hz hi))
    rw [F.hit_eq_some hb]
    change F.hit y (F.T^[b] x) = _
    by_cases hy : ∃ a : ℕ, ((F.T^[a] x : ℕ) : ℝ) ≤ y
    · let a := Nat.find hy
      have h1 : ((F.T^[a] x : ℕ) : ℝ) ≤ y := Nat.find_spec hy
      have h2 : ∀ i < a, y < ((F.T^[i] x : ℕ) : ℝ) :=
        fun _ hi => lt_of_not_ge (Nat.find_min hy hi)
      have hba : b ≤ a := Nat.find_min' hz (h1.trans hyz)
      have he : F.T^[a-b] (F.T^[b] x) = F.T^[a] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hba]
      have h3 : F.tau y (F.T^[b] x) = (↑(a-b) : ℕ∞) := by
        apply F.tau_eq_coe
        · rw [he]
          exact h1
        · intro i hi
          rw [← Function.iterate_add_apply]
          exact h2 _ (by omega)
      rw [F.hit_eq_some h3, he, F.hit_eq_some (F.tau_eq_coe h1 h2)]
    · have hn : ∀ i, y < ((F.T^[i] x : ℕ) : ℝ) :=
        fun i => lt_of_not_ge (fun hi => hy ⟨i, hi⟩)
      rw [F.hit_eq_cemetery (F.tau_eq_top hn)]
      apply F.hit_eq_cemetery
      apply F.tau_eq_top
      intro i
      rw [← Function.iterate_add_apply]
      exact hn _
  · have hn : ∀ i, z < ((F.T^[i] x : ℕ) : ℝ) :=
      fun i => lt_of_not_ge (fun hi => hz ⟨i, hi⟩)
    rw [F.hit_eq_cemetery (F.tau_eq_top hn),
      F.hit_eq_cemetery (F.tau_eq_top fun i => hyz.trans_lt (hn i))]

/-- Use a fixed exponent in the uniform estimate to take fixed-height limits. -/
theorem entrance_event_tendsto {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {y : ℝ} (hy : 1 ≤ y) (s : Set Height) :
    Tendsto (fun X => (shell X).real (F.hit y ⁻¹' s)) atTop (𝓝 ((ν y).real s)) := by
  obtain ⟨c, C, hc, _, h⟩ := hν.2 (1/2) (by norm_num) (by norm_num)
  have hl : Tendsto (fun X => C * Real.log X ^ (-c)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul C
  have hνy := (hν.1 y hy).1
  have hs : MeasurableSet s := MeasurableSpace.measurableSet_top
  have hm : Measurable (F.hit y) := measurable_of_countable _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1/2)).eventually (eventually_ge_atTop y),
    hl.eventually (gt_mem_nhds hε)] with X hX hx he
  have hP := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  have hPm : IsProbabilityMeasure ((shell X).map (F.hit y)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hP
  have hb := (le_tvSup ((shell X).map (F.hit y)) (ν y) hs).trans (h X hX y hy hx)
  rw [Measure.real, Measure.map_apply hm hs] at hb
  rw [Real.dist_eq]
  exact hb.trans_lt he

/-- Eventwise convergence gives uniqueness on the specified domain of barriers. -/
theorem entrance_unique {ν ρ : ℝ → Measure Height}
    (hν : F.IsEntranceLimit ν) (hρ : F.IsEntranceLimit ρ) {y : ℝ} (hy : 1 ≤ y) :
    ν y = ρ y := by
  have := (hν.1 y hy).1
  have := (hρ.1 y hy).1
  apply Measure.ext
  intro s _
  have he := tendsto_nhds_unique (F.entrance_event_tendsto hν hy s)
    (F.entrance_event_tendsto hρ hy s)
  simpa [Measure.real, ENNReal.ofReal_toReal] using congrArg ENNReal.ofReal he

/-- Take the limit of the exact composition identity before comparing measures. -/
theorem entrance_projective {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν) :
    F.Projective ν := by
  intro y z hy hyz
  let f : Height → Height := fun o => match o with
    | .cemetery => .cemetery
    | .height i => F.hit y i
  change (ν z).map f = ν y
  have hm : Measurable f := fun _ _ => MeasurableSpace.measurableSet_top
  have hz := hy.trans hyz
  have := (hν.1 z hz).1
  have := (hν.1 y hy).1
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  have hl := F.entrance_event_tendsto hν hz (f ⁻¹' s)
  have he : F.hit z ⁻¹' (f ⁻¹' s) = F.hit y ⁻¹' s := by
    ext x
    change f (F.hit z x) ∈ s ↔ _
    rw [show f (F.hit z x) = F.hit y x from F.hit_comp hyz x]
    rfl
  rw [he] at hl
  have heq := tendsto_nhds_unique hl (F.entrance_event_tendsto hν hy s)
  simpa [Measure.real, ENNReal.ofReal_toReal] using congrArg ENNReal.ofReal heq

/-- Pass from the shell deadline to cemetery mass at a fixed barrier. -/
theorem deadline_of_shell {ν : ℝ → Measure Height} (hν : F.IsEntranceLimit ν)
    {A C d : ℝ} (hA : 0 < A) (hC : 0 < C) (hd : 0 < d)
    (hlate : ∀ X y : ℝ, 3 ≤ X → 1 ≤ y → y ≤ X →
      (shell X).real {n | F.tau y n = ⊤ ∨ A * Real.log (2 * X) < ((F.tau y n).toNat : ℝ)}
        ≤ C * y ^ (-d)) : F.Deadline ν := by
  refine ⟨A, C, d, hA, hC, hd, hlate, fun y hy => ?_⟩
  apply le_of_tendsto (F.entrance_event_tendsto hν hy {Height.cemetery})
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop y] with X hX hyX
  have hP := isProbabilityMeasure_shell (by linarith : 1 ≤ X)
  refine le_trans (measureReal_mono ?_) (hlate X y hX hy hyX)
  intro x hx
  left
  change F.hit y x = .cemetery at hx
  by_contra h
  simp [hit, h] at hx


end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
