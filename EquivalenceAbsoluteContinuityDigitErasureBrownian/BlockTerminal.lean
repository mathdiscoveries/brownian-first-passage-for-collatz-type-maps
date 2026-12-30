/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockLaw
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathVector
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.TransportLanding
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.GaussianTest

/-!
# The terminal interval and limiting landing
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- On the terminal interval a crude estimate by the entire deadline suffices. -/
theorem terminal_size (hv : 0 < F.v) {x : ℕ} {y z T A : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ Real.exp T) (ht : F.tau y x ≠ ⊤)
    (ha : ((F.tau y x).toNat : ℝ) ≤ A) (k : ℕ) :
    ‖F.Vk k (Real.exp T) x z‖ ≤
      Fintype.card (Option (Fin k → Fin F.p)) * (A+1+T/F.v) := by
  have hh : (F.tau z x).toNat ≤ (F.tau y x).toNat :=
    (Nat.le_add_right ..).trans (F.time_split hyz ht).2.ge
  have hb := (Nat.cast_le (α := ℝ)).mpr hh |>.trans ha
  have hz' := hy.trans hyz
  have hl := Real.log_nonneg hz'
  have hu := Real.log_le_log (zero_lt_one.trans_le hz') hz
  rw [Real.log_exp] at hu
  have hm := div_nonneg (hl.trans hu) hv.le
  refine (euclidean_le_oneNorm _).trans ((sum_le_sum (g := fun _ => A+1+T/F.v) ?_).trans ?_)
  · intro o _
    cases o with
    | none =>
      change |((F.tau z x).toNat : ℝ) - Real.log (Real.exp T/z)/F.v| ≤ _
      rw [Real.log_div (Real.exp_pos _).ne' (zero_lt_one.trans_le hz').ne',Real.log_exp,abs_le]
      have hu' := div_le_div_of_nonneg_right (show T-Real.log z ≤ T by linarith) hv.le
      have hh' := div_nonneg (sub_nonneg.mpr hu) hv.le
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (F.tau z x).toNat]
    | some w =>
      let p := ((F.p:ℝ)^k)⁻¹
      have hp : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
        (show 1 ≤ (F.p:ℝ) by exact_mod_cast (show 1 ≤ F.p by have := F.hp; omega)))
      have hp' : 0 ≤ p := by unfold p; positivity
      have hw : F.wordCount k z x w ≤ (F.tau z x).toNat + 1 :=
        (card_filter_le ..).trans (card_range _).le
      have hw' : (F.wordCount k z x w : ℝ) ≤ (F.tau z x).toNat + 1 := by exact_mod_cast hw
      change |(F.wordCount k z x w : ℝ) - p * (F.tau z x).toNat| ≤ _
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (F.wordCount k z x w)]
  · rw [sum_const,card_univ,nsmul_eq_mul]

/-- Couple just the landing to a prescribed limit, keeping a separate late-event bound. -/
theorem terminal_transport {T y r A p : ℝ} (ht : 0 ≤ T) (hr : 0 < r) (hr' : r ≤ 1)
    (μ : Measure Height) [IsProbabilityMeasure μ]
    (hv : tvSup ((shell (Real.exp T)).map (F.hit y)) μ ≤ r^2)
    (hp : (shell (Real.exp T)).real {x | F.tau y x = ⊤ ∨ A < ((F.tau y x).toNat : ℝ)} ≤ p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ) (Z : Ω → Height),
      IsProbabilityMeasure P ∧ MeasurePreserving N P (shell (Real.exp T)) ∧
      MeasurePreserving Z P μ ∧ P.real {ω | F.tau y (N ω) = ⊤ ∨
        A < ((F.tau y (N ω)).toNat : ℝ) ∨ F.hit y (N ω) ≠ Z ω} ≤ p + (p+r) := by
  have hX := Real.one_le_exp ht
  have := isProbabilityMeasure_shell hX
  have : IsProbabilityMeasure ((shell (Real.exp T)).map (F.hit y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have : MeasurableSingletonClass Height := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := height_countable
  have htest (φ : Height → ℝ → ℝ) (hf : ∀ i x, φ i x ∈ Set.Icc (0:ℝ) 1)
      (_ : ∀ i x z, |φ i x - φ i z| ≤ dist x z) :
      (∫ n, φ (F.hit y n) 0 ∂shell (Real.exp T)) ≤ (∫ i, φ i 0 ∂μ) + r^2 := by
    have hm := measurable_of_countable (fun i => φ i 0)
    have h := (integral_unit_tv _ μ hm (fun i => hf i 0)).trans hv
    rw [integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable] at h
    linarith
  obtain ⟨Ω,m,P,N,Z,hP,hn,hz,he⟩ := F.shell_transport μ hX y (fun _ => (0:ℝ))
    (B := id) (Z := fun _ => (0:ℝ)) measurable_id measurable_const hr hr' htest
  refine ⟨Ω,m,P,N,Z,hP,hn,hz,?_⟩
  apply charge_bad (pull_bad hn hp)
  refine (measureReal_mono ?_).trans (he.trans (add_le_add_left
    ((measureReal_mono ?_).trans hp) _))
  · intro ω h
    exact Or.inr (Or.inl (h.2.resolve_left (fun a => h.1 (Or.inl a)) |>.resolve_left
      (fun a => h.1 (Or.inr a))))
  · exact fun _ h => Or.inl h

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
