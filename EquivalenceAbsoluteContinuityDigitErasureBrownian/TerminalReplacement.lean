/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ShortenTests

/-!
# Short terminal data with explicit error terms
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Lemma 14 before the probability estimates. The three errors are for
discarding inequalities, refreshing digits and stopping the offset. -/
theorem terminal_replacement (hq : 0 < F.q) {Y : ℝ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : ∀ y ∈ S, Y / (2 * F.p) ≤ (y : ℝ) ∧ (y : ℝ) ≤ Y)
    (X : ℝ) {k n m a b : ℕ} {δ : ℝ} (ha : a < n) (ha' : a ≤ ⌊δ * m⌋₊)
    (hb : b ≤ n) (hL : (F.q : ℝ)^(n * F.dstar) ≤ Y) (hm : m ≤ n * F.dstar)
    (f : ℕ → Marks F.p k → ℝ) (hf : ∀ y z, |f y z| ≤ 1) :
    let φ := fun J y => f y (F.marks k δ n m J)
    |(∑ w : Fin n → Fin F.p, ∑ y ∈ S,
       φ (F.extendWord w) y * F.inverseWeight X Y n y (F.extendWord w)) -
     F.bandForm S n (F.frontTest X Y n a φ) (fun _ => m) (F.offset b)| ≤
      16 * F.p * (F.letters.real (F.lateViolation a n) + F.markedTV k δ n m +
        F.letters.real {J | F.expSum b J < m}) := by
  let φ := fun J y => f y (F.marks k δ n m J)
  have hφ : ∀ J y, |φ J y| ≤ 1 := fun _ _ => hf _ _
  obtain ⟨g,hg,he⟩ := F.frontTest_factor X Y (le_min ha.le ha') f hf
  have h1 := F.shorten_tests hq hY hS X ha hL φ hφ
  have h2 := F.refresh_density hq hY hS k δ n m _ le_rfl hm hL g hg
  have h3 := F.stop_density hq hY hS hb
    ((pow_le_pow_right₀ (show (1 : ℝ) ≤ F.q by exact_mod_cast hq) hm).trans hL)
    _ (F.frontTest_le X Y n a φ hφ)
  have hge : (fun J y => g y (F.marks k δ n m J)) = F.frontTest X Y n a φ :=
    funext fun J => funext (he J)
  dsimp only at h2 ⊢
  rw [hge] at h2
  rw [← F.bandForm_inverse X Y S n φ,mul_add,mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h1 h2)) h3)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
