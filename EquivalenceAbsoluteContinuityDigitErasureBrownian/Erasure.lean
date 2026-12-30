/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ManyStarts
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.MiddleRange
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.AbsCont

/-!
# Classification of the offset law and marked digit erasure
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

/-- Positive drift is equivalent to all polynomial orders of joint digit erasure,
uniformly in both lengths with a fixed positive prefix fraction for each word length. -/
theorem drift_pos_iff_uniform_erasure (F : Table) (hF : F.Admissible) :
    0 < F.v ↔ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A) :=
  ⟨fun hv k hk => F.uniform_erasure_of_manyGoodStarts hF hv hk (F.manyGoodStarts hF hv k),
    F.drift_pos_of_uniform_erasure hF⟩

/-- Positive drift is equivalent to absolute continuity of the limiting offset
law with respect to Haar probability, including composite bases. -/
theorem drift_pos_iff_absolutelyContinuous (F : Table) (hF : F.Admissible) :
    0 < F.v ↔ F.offsetLaw ≪ haar F.q :=
  ⟨fun hv => F.absolutelyContinuous_of_uniform_erasure hF ((F.drift_pos_iff_uniform_erasure hF).mp hv),
    F.drift_pos_of_absolutelyContinuous hF⟩

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
