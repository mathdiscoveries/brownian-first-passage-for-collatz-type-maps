/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Defs

/-!
# Basic facts about the definitions

* The `q`-adic integers `QAdic q`: membership of the levels, convergence as eventual agreement
  at every level, the Hausdorff property, the partial sums of `fromDigits` and their limit, the
  digits of `fromDigits`, and the measurability of `fromDigits` on digit sequences.
* `digitsLaw q` and `haar q` are probability measures for `q > 0`.
* First passage: `Table.tau` and `Table.hit` from the iterates of `Table.T`.
* `tvSup` lies in `[0, 1]` for probability measures and vanishes on equal measures.
* `shell X` is the uniform probability on `{n : X ≤ n < 2X}` for `X ≥ 1`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology

section QAdicBasic

variable {q : ℕ}

/-- Membership in the level-`n` submodule is divisibility by `q ^ n`. -/
theorem mem_level_iff (n : ℕ) (z : ℤ) :
    z ∈ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ) ↔ (q : ℤ) ^ n ∣ z := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem mk_eq_mk_iff (n : ℕ) (a b : ℤ) :
    (Submodule.Quotient.mk a : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) =
      Submodule.Quotient.mk b ↔ (q : ℤ) ^ n ∣ a - b := by
  rw [Submodule.Quotient.eq, mem_level_iff]

theorem eval_natCast (n m : ℕ) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m (n : QAdic q) =
      Submodule.Quotient.mk (n : ℤ) := by
  rfl

theorem eval_intCast (z : ℤ) (m : ℕ) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ m (z : QAdic q) =
      Submodule.Quotient.mk z := by
  rfl

theorem qadic_ext {x y : QAdic q}
    (h : ∀ n, AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n y) : x = y :=
  AdicCompletion.ext fun n => h n

/-- Convergence in `ℤ_q` is eventual agreement at every level. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} (f : α → QAdic q) (x : QAdic q) :
    Tendsto f l (𝓝 x) ↔ ∀ n, ∀ᶠ a in l,
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (f a) =
        AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x := by
  let _ : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  change Tendsto f l (@nhds _ (TopologicalSpace.induced _ Pi.topologicalSpace) x) ↔ _
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure, Function.comp_apply]

instance instT2SpaceQAdic : T2Space (QAdic q) := by
  let _ : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  have hinj : Function.Injective
      (fun x : QAdic q => fun n : ℕ => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x) :=
    fun x y h => qadic_ext fun n => congrFun h n
  exact @T2Space.of_injective_continuous _ _ _ _ _ _ hinj continuous_induced_dom

instance instBorelSpaceQAdic : BorelSpace (QAdic q) := ⟨rfl⟩

/-- The integer partial sum `Σ_{i<N} a_i q^i`. -/
def partialSum (q : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i ∈ Finset.range N, a i * q ^ i

theorem pow_dvd_partialSum_sub (a : ℕ → ℕ) {n N : ℕ} (h : n ≤ N) :
    (q : ℤ) ^ n ∣ ((partialSum q a N : ℕ) : ℤ) - (partialSum q a n : ℕ) := by
  unfold partialSum
  rw [← Finset.sum_range_add_sum_Ico _ h]
  push_cast
  simp only [add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact Dvd.dvd.mul_left (pow_dvd_pow _ hi.1) _

/-- The element of `ℤ_q` with digits `a`, as a compatible family. -/
def fromDigitsElem (q : ℕ) (a : ℕ → ℕ) : QAdic q :=
  ⟨fun n => Submodule.Quotient.mk ((partialSum q a n : ℕ) : ℤ), by
    intro m n hmn
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [mk_eq_mk_iff]
    exact pow_dvd_partialSum_sub a hmn⟩

theorem eval_fromDigitsElem (a : ℕ → ℕ) (n : ℕ) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (fromDigitsElem q a) =
      Submodule.Quotient.mk ((partialSum q a n : ℕ) : ℤ) := rfl

theorem tendsto_partialSum (a : ℕ → ℕ) :
    Tendsto (fun N => ((partialSum q a N : ℕ) : QAdic q)) atTop (𝓝 (fromDigitsElem q a)) := by
  rw [tendsto_nhds_iff]
  intro n
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [eval_natCast, eval_fromDigitsElem, mk_eq_mk_iff]
  exact pow_dvd_partialSum_sub a hN

theorem fromDigits_eq (a : ℕ → ℕ) : fromDigits q a = fromDigitsElem q a :=
  (tendsto_partialSum a).limUnder_eq

theorem eval_fromDigits (a : ℕ → ℕ) (n : ℕ) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (fromDigits q a) =
      Submodule.Quotient.mk ((∑ i ∈ Finset.range n, a i * q ^ i : ℕ) : ℤ) := by
  rw [fromDigits_eq]; rfl

/-- A level of `fromDigits` depends only on the digits below that level. -/
theorem eval_fromDigits_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (fromDigits q a) =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (fromDigits q b) := by
  rw [eval_fromDigits, eval_fromDigits]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem continuous_fromDigits_fin :
    Continuous (fun a : ℕ → Fin q => fromDigits q fun i => (a i : ℕ)) := by
  let _ : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  show Continuous fun a : ℕ → Fin q =>
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n (fromDigits q fun i => (a i : ℕ))
  have : (fun a : ℕ → Fin q => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n
      (fromDigits q fun i => (a i : ℕ))) =
      (fun b : Fin n → Fin q => (Submodule.Quotient.mk
        (((∑ i : Fin n, (b i : ℕ) * q ^ (i : ℕ) : ℕ)) : ℤ) :
          ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ))) ∘
        (fun a i => a i) := by
    funext a
    simp only [Function.comp_apply, eval_fromDigits]
    congr 2
    exact (Fin.sum_univ_eq_sum_range (fun i => (a i : ℕ) * q ^ i) n).symm
  rw [this]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply _)

theorem measurable_fromDigits_fin :
    Measurable (fun a : ℕ → Fin q => fromDigits q fun i => (a i : ℕ)) :=
  continuous_fromDigits_fin.measurable

/-- The sets `{x : x ≡ c mod q^n}` are measurable. -/
theorem measurableSet_eval_eq (n : ℕ)
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) :
    MeasurableSet {x : QAdic q | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x = c} := by
  let _ : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  have hc : Continuous fun x : QAdic q => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x :=
    (continuous_apply n).comp continuous_induced_dom
  exact ((isOpen_discrete {c}).preimage hc).measurableSet

theorem isProbabilityMeasure_digitsLaw (hq : 0 < q) : IsProbabilityMeasure (digitsLaw q) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  unfold digitsLaw
  infer_instance

theorem isProbabilityMeasure_haar (hq : 0 < q) : IsProbabilityMeasure (haar q) := by
  have := isProbabilityMeasure_digitsLaw hq
  unfold haar
  infer_instance

theorem partialSum_lt (a : ℕ → ℕ) (ha : ∀ i, a i < q) (n : ℕ) : partialSum q a n < q ^ n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have h1 : partialSum q a (n + 1) = partialSum q a n + a n * q ^ n := by
      simp [partialSum, Finset.sum_range_succ]
    rw [h1, pow_succ]
    have h2 : a n + 1 ≤ q := ha n
    nlinarith [Nat.mul_le_mul_right (q ^ n) h2]

theorem out_emod_eq (n : ℕ) (z : ℤ) :
    (Quotient.out (Submodule.Quotient.mk z :
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) : ℤ) % ((q : ℤ) ^ n) =
      z % ((q : ℤ) ^ n) := by
  have h : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk z :
      ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ))) :
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) = Submodule.Quotient.mk z :=
    Quotient.out_eq _
  rw [mk_eq_mk_iff] at h
  exact (Int.modEq_iff_dvd.mpr h).symm

/-- The digits of `fromDigits q a` are the terms of `a`, when every term is below `q`. -/
theorem digit_fromDigits (a : ℕ → ℕ) (ha : ∀ i, a i < q) (i : ℕ) :
    digit q (fromDigits q a) i = a i := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  unfold digit
  rw [eval_fromDigits, out_emod_eq]
  change (((partialSum q a (i + 1) : ℕ) : ℤ) % ((q : ℤ) ^ (i + 1))).toNat / q ^ i = a i
  have hlt := partialSum_lt a ha (i + 1)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt), Int.toNat_natCast]
  have h1 : partialSum q a (i + 1) = partialSum q a i + a i * q ^ i := by
    simp [partialSum, Finset.sum_range_succ]
  rw [h1, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (partialSum_lt a ha i), zero_add]

theorem isUnit_natCast_adicCompletion {p q : ℕ} (h : Nat.Coprime p q) :
    IsUnit (p : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ) := by
  have hg : ∀ n : ℕ, Int.gcd (p : ℤ) ((q : ℤ) ^ n) = 1 := fun n => by
    rw [← Nat.cast_pow, Int.gcd_natCast_natCast]
    exact Nat.Coprime.pow_right n h
  have hz : ∀ n : ℕ, (q : ℤ) ^ n ∣ (p : ℤ) * Int.gcdA p ((q : ℤ) ^ n) - 1 := fun n => by
    have := Int.gcd_eq_gcd_ab (p : ℤ) ((q : ℤ) ^ n)
    rw [hg n] at this
    exact ⟨-Int.gcdB p ((q : ℤ) ^ n), by push_cast at this; linarith⟩
  let u : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ :=
    ⟨fun n => Submodule.Quotient.mk (Int.gcdA p ((q : ℤ) ^ n)), by
    intro m n hmn
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [mk_eq_mk_iff]
    have h1 : (q : ℤ) ^ m ∣ (p : ℤ) * (Int.gcdA p ((q : ℤ) ^ n) - Int.gcdA p ((q : ℤ) ^ m)) := by
      have h2 := (pow_dvd_pow (q : ℤ) hmn).trans (hz n)
      have h3 := hz m
      have : (p : ℤ) * (Int.gcdA p ((q : ℤ) ^ n) - Int.gcdA p ((q : ℤ) ^ m)) =
          ((p : ℤ) * Int.gcdA p ((q : ℤ) ^ n) - 1) - ((p : ℤ) * Int.gcdA p ((q : ℤ) ^ m) - 1) := by
        ring
      rw [this]
      exact dvd_sub h2 h3
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h1 (by rw [Int.gcd_comm]; exact hg m)⟩
  refine IsUnit.of_mul_eq_one u (AdicCompletion.ext fun n => ?_)
  rw [AdicCompletion.val_mul, AdicCompletion.val_one]
  change (Ideal.Quotient.mk _ (p : ℤ)) * Ideal.Quotient.mk _ (Int.gcdA p ((q : ℤ) ^ n)) = 1
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  have : (p : ℤ) * Int.gcdA p ((q : ℤ) ^ n) - 1 ∈
      ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ) :=
    (mem_level_iff n _).mpr (hz n)
  exact this

/-- A natural number coprime to `q` is a unit of `ℤ_q`. -/
theorem isUnit_natCast_of_coprime {p q : ℕ} (h : Nat.Coprime p q) : IsUnit (p : QAdic q) :=
  isUnit_natCast_adicCompletion h

end QAdicBasic

/-! ## First passage -/

namespace Table

variable (F : Table)

/-- `τ_y(x) = s` when `T^s(x) ≤ y` and `T^a(x) > y` for every `a < s`. -/
theorem tau_eq_coe {y : ℝ} {x s : ℕ} (hs : ((F.T^[s] x : ℕ) : ℝ) ≤ y)
    (hlt : ∀ a < s, y < ((F.T^[a] x : ℕ) : ℝ)) : F.tau y x = s := by
  apply le_antisymm (iInf₂_le s hs)
  refine le_iInf₂ fun a ha => ?_
  by_contra hc
  exact absurd ha (not_le.mpr (hlt a (by exact_mod_cast not_le.mp hc)))

/-- `τ_y(x) = ∞` when every iterate stays above `y`. -/
theorem tau_eq_top {y : ℝ} {x : ℕ} (h : ∀ a, y < ((F.T^[a] x : ℕ) : ℝ)) : F.tau y x = ⊤ :=
  le_antisymm le_top (le_iInf₂ fun a ha => absurd ha (not_le.mpr (h a)))

/-- `τ_y(x) = 0` when `x ≤ y`. -/
theorem tau_eq_zero {y : ℝ} {x : ℕ} (h : (x : ℝ) ≤ y) : F.tau y x = 0 := by
  have := F.tau_eq_coe (s := 0) (y := y) (x := x) h (fun a ha => absurd ha (Nat.not_lt_zero a))
  simpa using this

theorem hit_eq_some {y : ℝ} {x s : ℕ} (h : F.tau y x = s) :
    F.hit y x = .height (F.T^[s] x) := by
  simp [hit, h]

theorem hit_eq_cemetery {y : ℝ} {x : ℕ} (h : F.tau y x = ⊤) : F.hit y x = .cemetery := by
  simp [hit, h]

end Table

/-! ## Total variation -/

section TV

variable {α : Type*} [MeasurableSpace α]

theorem tvSup_bddAbove (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun s : {s : Set α // MeasurableSet s} => |μ.real s.1 - ν.real s.1|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : μ.real s.1 ≤ 1 := measureReal_le_one
  have h2 : ν.real s.1 ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ μ.real s.1 := measureReal_nonneg
  have h4 : 0 ≤ ν.real s.1 := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

theorem le_tvSup (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) : |μ.real s - ν.real s| ≤ tvSup μ ν :=
  le_ciSup (f := fun s : {s : Set α // MeasurableSet s} => |μ.real s.1 - ν.real s.1|)
    (tvSup_bddAbove μ ν) ⟨s, hs⟩

theorem tvSup_nonneg (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tvSup μ ν :=
  (abs_nonneg _).trans (le_tvSup μ ν MeasurableSet.empty)

theorem tvSup_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvSup μ ν ≤ 1 := by
  apply ciSup_le
  intro s
  have h1 : μ.real s.1 ≤ 1 := measureReal_le_one
  have h2 : ν.real s.1 ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ μ.real s.1 := measureReal_nonneg
  have h4 : 0 ≤ ν.real s.1 := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

theorem tvSup_self (μ : Measure α) : tvSup μ μ = 0 := by
  simp [tvSup]

end TV

/-! ## The shell -/

theorem shellSet_finite (X : ℝ) : {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}.Finite :=
  (Set.finite_Iio ⌈2 * X⌉₊).subset fun n hn => by
    simp only [Set.mem_Iio]
    exact Nat.lt_ceil.mpr hn.2

theorem shellSet_nonempty {X : ℝ} (hX : 1 ≤ X) : {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}.Nonempty :=
  ⟨⌈X⌉₊, Nat.le_ceil X, by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)]⟩

theorem isProbabilityMeasure_shell {X : ℝ} (hX : 1 ≤ X) : IsProbabilityMeasure (shell X) :=
  isProbabilityMeasure_uniformOn (shellSet_finite X) (shellSet_nonempty hX)

/-- The shell is carried by `{n : X ≤ n < 2X}`. -/
theorem shell_support {X : ℝ} (hX : 1 ≤ X) :
    shell X {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X} = 1 :=
  uniformOn_self (shellSet_finite X) (shellSet_nonempty hX)

/-! ## The laws of the letters -/

namespace Table

variable (F : Table)

instance instNonemptyFinP : Nonempty (Fin F.p) :=
  ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two F.hp⟩⟩

instance isProbabilityMeasure_letters : IsProbabilityMeasure F.letters := by
  unfold letters; infer_instance

instance isProbabilityMeasure_lettersZ : IsProbabilityMeasure F.lettersZ := by
  unfold lettersZ; infer_instance

theorem isProbabilityMeasure_erasureSpace (hq : 0 < F.q) :
    IsProbabilityMeasure F.erasureSpace := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  unfold erasureSpace; infer_instance

/-- Each letter is uniform. -/
theorem letters_eval (i : ℕ) (s : Set (Fin F.p)) :
    F.letters ((fun J => J i) ⁻¹' s) = uniformOn Set.univ s := by
  rw [← Measure.map_apply (measurable_pi_apply i) (MeasurableSet.of_discrete)]
  unfold letters
  rw [Measure.infinitePi_map_eval]

theorem lettersZ_eval (i : ℤ) (s : Set (Fin F.p)) :
    F.lettersZ ((fun I => I i) ⁻¹' s) = uniformOn Set.univ s := by
  rw [← Measure.map_apply (measurable_pi_apply i) (MeasurableSet.of_discrete)]
  unfold lettersZ
  rw [Measure.infinitePi_map_eval]

end Table

theorem digitsLaw_eval {q : ℕ} (hq : 0 < q) (i : ℕ) (s : Set (Fin q)) :
    digitsLaw q ((fun a => a i) ⁻¹' s) = uniformOn Set.univ s := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [← Measure.map_apply (measurable_pi_apply i) (MeasurableSet.of_discrete)]
  unfold digitsLaw
  rw [Measure.infinitePi_map_eval]

end EquivalenceAbsoluteContinuityDigitErasureBrownian
