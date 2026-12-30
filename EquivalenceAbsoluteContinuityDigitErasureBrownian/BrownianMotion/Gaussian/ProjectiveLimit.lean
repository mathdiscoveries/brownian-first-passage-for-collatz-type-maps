module
/-
Copyright (c) 2026 Tyler B. Hughes (adaptations). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.KolmogorovExtension4.KolmogorovExtension
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Pre-Brownian motion as a projective limit

-/

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

open BrownianReal

noncomputable
def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance IsProbabilityMeasure_gaussianLimit :
    IsProbabilityMeasure gaussianLimit :=
  isProbabilityMeasure_projectiveLimit isProjectiveMeasureFamily_projectiveFamily

lemma isProjectiveLimit_gaussianLimit :
    IsProjectiveLimit gaussianLimit projectiveFamily :=
  isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily


end ProbabilityTheory
