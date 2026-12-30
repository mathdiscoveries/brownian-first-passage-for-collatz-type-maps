/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.RetainReverse

/-!
# Concentration of overlapping counts on a finite inverse segment
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Deviation event with room for windows crossing the right endpoint. -/
def TypicalWord (k : ℕ) (r : ℝ) {n : ℕ} (u : Fin n → Fin F.p) : Prop :=
  |(F.wordSum u:ℝ) - n*F.mu| ≤ r ∧ ∀ w : Fin k → Fin F.p,
    |(listWordCount k (F.forwardString n (F.extendWord u)) w : ℝ) -
      ((F.p : ℝ)^k)⁻¹*n| ≤ r+k

theorem typical_of_prefix {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {I : ℤ → Fin F.p} {r : ℝ}
    (h : ‖F.prefixVec k n I‖ ≤ r) : F.TypicalWord k r (F.reversedWindow n I) := by
  constructor
  · rw [F.reversedWindow_sum]
    have hh := (PiLp.norm_apply_le (F.prefixVec k n I) none).trans h
    simpa [prefixVec,Yvec,sum_sub_distrib] using hh
  intro w
  rw [F.reversedWindow_string]
  let P (a : ℕ) := ∀ i : Fin k, I ((a:ℤ)+i.val) = w i
  let f (a : ℕ) : ℝ := if P a then 1 else 0
  have he : (listWordCount k (List.ofFn (F.windowZ n 0 I)) w : ℝ) =
      ∑ a ∈ range (n+1-k), f a := by
    have heq : listWordCount k (List.ofFn (F.windowZ n 0 I)) w =
        ((range (n+1-k)).filter P).card := by
      unfold listWordCount
      congr 1
      ext a
      simp only [mem_filter,mem_range,List.length_ofFn]
      by_cases ha : a+k ≤ n
      · have hlt (i : Fin k) : a+i.val < n := by omega
        simp [ha,show a < n+1-k by omega,show a < n+1 by omega,hlt,windowZ,P]
      · simp [ha,show ¬ a < n+1-k by omega]
    rw [heq,natCast_card_filter]
  have hs : n+1-k ≤ n := by omega
  have hc : ((Ico (n+1-k) n).card : ℝ) ≤ k := by
    rw [Nat.card_Ico]
    exact_mod_cast (show n - (n+1-k) ≤ k by omega)
  have htail : |∑ a ∈ Ico (n+1-k) n, f a| ≤ (k : ℝ) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g := fun _ => (1 : ℝ)) (fun i _ => ?_)).trans ?_)
    · unfold f; split <;> norm_num
    · simpa using hc
  have h1 := (PiLp.norm_apply_le (F.prefixVec k n I) (some w)).trans h
  have h2 : |(∑ a ∈ range n, f a) - n * ((F.p : ℝ) ^ k)⁻¹| ≤ r := by
    simpa [prefixVec,Yvec,sum_sub_distrib,f,P] using h1
  rw [← sum_range_add_sum_Ico f hs] at h2
  rw [he,mul_comm (((F.p : ℝ)^k)⁻¹)]
  rw [abs_le] at htail h2 ⊢
  constructor <;> linarith

theorem atypical_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a n : ℕ) (r : ℝ), 0 ≤ r →
      F.letters.real {J | ¬ F.TypicalWord k r (F.middleWord a n J)} ≤
        C * Real.exp (-c * r^2 / n) := by
  obtain ⟨c,C,hc,hC,h⟩ := F.Yvec_sum_tail hk
  refine ⟨c,C,hc,hC,?_⟩
  intro a n r hr
  let S := {u : Fin n → Fin F.p | ¬ F.TypicalWord k r u}
  change F.letters.real (F.middleWord a n ⁻¹' S) ≤ _
  rw [← map_measureReal_apply (show Measurable (F.middleWord a n) by unfold middleWord; fun_prop)
    (show MeasurableSet S from .of_discrete), ← F.reversedWindow_law,
    map_measureReal_apply (show Measurable (F.reversedWindow n) by unfold reversedWindow; fun_prop)
      (show MeasurableSet S from .of_discrete)]
  refine (measureReal_mono ?_).trans (h 0 n r hr)
  intro I hi
  exact le_of_not_gt fun hlt => hi (F.typical_of_prefix hk hlt.le)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
