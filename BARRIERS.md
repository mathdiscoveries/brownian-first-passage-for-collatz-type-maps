# Formalization status (`EquivalenceAbsoluteContinuityDigitErasureBrownian`)

**Remaining barriers: 0 of 18 compared statements. External hypotheses: 0.**

The 18 proved compared theorems use no `sorry`, no `native_decide`, no external hypothesis and
the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Status of the compared theorems

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `Table.T_spec` | proved | `Elementary` |
| 2 | `Table.isUnit_natCast_p` | proved | `Elementary` |
| 3 | `Table.fromDigits_tendsto` | proved | `Elementary` |
| 4 | `Table.mu_pos` | proved | `Elementary` |
| 5 | `Table.sigma_pos` | proved | `Elementary` |
| 6 | `Table.expSum_tendsto_ae` | proved | `Elementary` |
| 7 | `Table.offset_tendsto_ae` | proved | `Elementary` |
| 8 | `Table.drift_ne_zero` | proved | `Elementary` |
| 9 | `Table.drift_pos_iff_absolutelyContinuous` | proved | `Erasure` |
| 10 | `Table.drift_pos_iff_uniform_erasure` | proved | `Erasure` |
| 11 | `Table.drift_pos_iff_clock_coupling` | proved | `Classification` |
| 12 | `Table.offsetLaw_mutuallySingular_of_drift_neg` | proved | `Singular` |
| 13 | `Table.clock_coefficients` | proved | `Classification` |
| 14 | `Table.entrance_limit` | proved | `EntranceResults` |
| 15 | `Table.joint_coupling` | proved | `Classification` |
| 16 | `Table.deadline` | proved | `EntranceResults` |
| 17 | `Table.conditional_path_limit` | proved | `Classification` |
| 18 | `branchPowerClassification` | proved | `Classification` |

## Proof dependencies

All compared statements are proved without external hypotheses. For admissible tables
the two-logarithm estimate in `PhaseGap` uses the port of the Matveev project.
For positive drift and integer k ≥ 1, the proof of the joint coupling for
each B > 0 and each family satisfying (b) uses finite convex separation
in place of Strassen's theorem. It constructs the Brownian path from independent
segments. The scalar construction uses the Kolmogorov extension theorem and
a continuous modification. The library handles singular covariance as well.

The proof of (a) uses the entrance law and deadline in (b) and (c).
Projection to the clock gives the forward direction of (iv) from positive
drift. The proof of (d) uses (a) at B = 1/8 and conditions on an integer
landing of positive limiting mass. The proof of the reverse implication
from (iv) uses the initial itinerary at a single time.
