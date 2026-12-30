/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkIntegral
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WalkFlux

/-!
# A renewal estimate uniform over translates between the endpoints
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)
/-- Scalar renewal estimate once the time window straddles the level
with high probability. The scale parameter P will be Δ^(1/101). -/
theorem walk_limit (hF : F.Admissible) (hv : 0 < F.v) :
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ l u : ℕ,
    l ≤ u → P^100 * P^((1:ℝ)/2) ≤ (l:ℝ) → (u:ℝ)-l ≤ P^51 →
    ∀ x, |F.walkSlice above l x| ≤ P^(-e) →
      |F.walkSlice above u x - 1| ≤ P^(-e) →
      |F.walkWindow shellWeight l u x - 1/F.v| ≤ C * P^(-e) := by
  obtain ⟨e,he,hh⟩ := F.interpolate_window hF
  let B := 8/F.v+1
  refine ⟨e,3*B+(B+2)/F.v,he,by unfold B; positivity,?_⟩
  have hs : ∀ᶠ P : ℝ in atTop, ∀ i, |F.branchStep i| ≤ P/2 :=
    eventually_all.mpr fun i => (eventually_ge_atTop (2 * |F.branchStep i|)).mono
      fun P h => by linarith
  filter_upwards [hh,hs,eventually_ge_atTop (2 * Real.log 2),
    eventually_ge_atTop 1,(tendsto_rpow_neg_atTop he).eventually
      (ge_mem_nhds (by positivity : 0 < F.v/2))] with P h hs' hL hP hE
  intro l u hlu hl hu x hx hy
  obtain ⟨M,hM,hg⟩ := h l u hlu hl hu x
  have h0 : 0 < P := by linarith
  obtain ⟨hm,hr⟩ := flux_normalize hv hM (by positivity) hE
    (Real.rpow_le_one_of_one_le_of_nonpos hP (neg_nonpos.mpr he.le))
    (Real.rpow_le_one_of_one_le_of_nonpos hP (neg_nonpos.mpr he.le))
    (F.window_flux hlu (fun i => hg _ (hs' i))) hy hx
  have hw := F.window_shell_bound (l := l) (r := u) (x := x) (M := M)
    (E := P^(-e)*(M+1)) (fun a ha ha' => hg _ (by rw [abs_neg,abs_of_nonneg ha]; linarith))
  refine (abs_sub_le _ M _).trans ((add_le_add hw hr).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hm 1) (by positivity : 0 ≤ P^(-e))) (by norm_num : (0:ℝ) ≤ 3))
    (le_refl _)).trans_eq (by unfold B; ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
