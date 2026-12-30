/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.BlockUnit
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.PathConditional
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockUnique
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockConverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ClockProjection
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Erasure

/-!
# The branch-power classification

The joint coupling gives both the scalar clock and the conditional path limit.
The converse uses the initial coded segment of an expanding orbit.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Table

/-- (a): if `v > 0`, a family with property (b) exists, and for every such family `ν`,
every integer `k ≥ 1` and every `B > 0` the coupling `Table.JointCoupling k B ν` holds. -/
theorem joint_coupling (F : Table) (hF : F.Admissible) (hv : 0 < F.v) :
    (∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν) ∧
    ∀ ν : ℝ → Measure Height, F.IsEntranceLimit ν →
      ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 0 < B → F.JointCoupling k B ν := by
  exact ⟨(F.deadline hF hv).1,fun _ hν _ hk _ hB => F.joint_of_blocks hF hv hν hk hB⟩

/-- (d): if `v > 0`, a family with property (b) exists, and for every such family `ν`, every
real `y ≥ 1`, every integer `i` with `1 ≤ i ≤ y` and `ν_y({i}) > 0`, and every integer
`k ≥ 1`, the conditional path limit `Table.ConditionalPathLimit y i k` holds. -/
theorem conditional_path_limit (F : Table) (hF : F.Admissible) (hv : 0 < F.v) :
    (∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν) ∧
    ∀ ν : ℝ → Measure Height, F.IsEntranceLimit ν →
      ∀ (y : ℝ) (i k : ℕ), 1 ≤ y → 1 ≤ i → (i : ℝ) ≤ y → 0 < ν y {Height.height i} →
        1 ≤ k → F.ConditionalPathLimit y i k := by
  refine ⟨(F.joint_coupling hF hv).1,?_⟩
  intro ν hν y i k hy _ _ hi hk
  exact F.conditional_of_joint hF hv hν
    ((F.joint_coupling hF hv).2 ν hν k hk (1/8) (by norm_num)) hy hi

/-- If `v > 0`, (iv) holds with `a = 1/v` and `b = σ / v^{3/2}`, and these are the only
`a, b > 0` for which it holds. -/
theorem clock_coefficients (F : Table) (hF : F.Admissible) (hv : 0 < F.v) :
    (∀ B : ℝ, 0 < B → F.ClockCoupling (1 / F.v) (F.sigma / F.v ^ ((3 : ℝ) / 2)) B) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → (∀ B : ℝ, 0 < B → F.ClockCoupling a b B) →
        a = 1 / F.v ∧ b = F.sigma / F.v ^ ((3 : ℝ) / 2) := by
  obtain ⟨ν,hν⟩ := (F.joint_coupling hF hv).1
  have hc := fun (B : ℝ) (hB : 0 < B) => F.clock_of_joint hF hv hB
    ((F.joint_coupling hF hv).2 ν hν 1 le_rfl B hB)
  exact ⟨hc,F.clock_coefficients_of_canonical hF hv hc⟩

/-- (i) ⇔ (iv): `v > 0` if and only if there are `a, b > 0` such that the coupling
`Table.ClockCoupling a b B` holds for every `B > 0`. -/
theorem drift_pos_iff_clock_coupling (F : Table) (hF : F.Admissible) :
    0 < F.v ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ B : ℝ, 0 < B → F.ClockCoupling a b B := by
  refine ⟨fun hv => ?_,F.drift_pos_of_clock_coupling hF⟩
  have := F.sigma_pos hF
  exact ⟨_,_,one_div_pos.mpr hv,div_pos this (by positivity),(F.clock_coefficients hF hv).1⟩

end Table

/-- The whole theorem, for coprime `p, q ≥ 2`, exponents `d_j ≥ 0` that are not all equal and
offsets `r_j` with `q^{d_j} j + r_j ≡ 0 (mod p)` and `q^{d_j} n + r_j > 0` for every positive
`n ≡ j (mod p)`: `v ≠ 0`; each of (ii), (iii), (iv) is equivalent to (i) `v > 0`; `v < 0`
makes the law of `B_∞` singular; and if `v > 0`, then `a = 1/v`, `b = σ/v^{3/2}` are the only
coefficients in (iv), the family of (b) exists and is unique, and every family with property
(b) is projective and satisfies (a), (c) and (d). -/
theorem branchPowerClassification (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) (d : Fin p → ℕ) (r : Fin p → ℤ)
    (hd : ∃ i j, d i ≠ d j)
    (hcong : ∀ j : Fin p, (q : ℤ) ^ d j * (j.val : ℤ) + r j ≡ 0 [ZMOD (p : ℤ)])
    (hpos : ∀ (n : ℕ) (j : Fin p), 0 < n → n % p = j.val →
      0 < (q : ℤ) ^ d j * (n : ℤ) + r j) :
    let F : Table := ⟨p, q, hp, d, r⟩
    F.v ≠ 0 ∧
    (0 < F.v ↔ F.offsetLaw ≪ haar q) ∧
    (0 < F.v ↔ ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A)) ∧
    (0 < F.v ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ B : ℝ, 0 < B → F.ClockCoupling a b B) ∧
    (F.v < 0 → F.offsetLaw ⟂ₘ haar q) ∧
    (0 < F.v →
      (∀ a b : ℝ, 0 < a → 0 < b → (∀ B : ℝ, 0 < B → F.ClockCoupling a b B) →
        a = 1 / F.v ∧ b = F.sigma / F.v ^ ((3 : ℝ) / 2)) ∧
      (∃ ν : ℝ → Measure Height, F.IsEntranceLimit ν ∧
        ∀ ν' : ℝ → Measure Height, F.IsEntranceLimit ν' → ∀ y : ℝ, 1 ≤ y → ν' y = ν y) ∧
      ∀ ν : ℝ → Measure Height, F.IsEntranceLimit ν →
        F.Projective ν ∧
        (∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 0 < B → F.JointCoupling k B ν) ∧
        F.Deadline ν ∧
        ∀ (y : ℝ) (i k : ℕ), 1 ≤ y → 1 ≤ i → (i : ℝ) ≤ y → 0 < ν y {Height.height i} →
          1 ≤ k → F.ConditionalPathLimit y i k) := by
  let F : Table := ⟨p,q,hp,d,r⟩
  have hF : F.Admissible := ⟨hq,hc,hd,hcong,hpos⟩
  exact ⟨F.drift_ne_zero hF,F.drift_pos_iff_absolutelyContinuous hF,
    F.drift_pos_iff_uniform_erasure hF,F.drift_pos_iff_clock_coupling hF,
    F.offsetLaw_mutuallySingular_of_drift_neg hF,fun hv =>
      ⟨(F.clock_coefficients hF hv).2,(F.entrance_limit hF hv).1,fun ν hν =>
        ⟨(F.entrance_limit hF hv).2 ν hν,(F.joint_coupling hF hv).2 ν hν,
          (F.deadline hF hv).2 ν hν,(F.conditional_path_limit hF hv).2 ν hν⟩⟩⟩

end EquivalenceAbsoluteContinuityDigitErasureBrownian
