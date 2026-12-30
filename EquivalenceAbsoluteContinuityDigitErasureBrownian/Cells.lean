/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureSetup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The marked total variation as a finite sum over cells

A cell is a set `{μ} × {x : x ≡ c mod q^L}` of `Marks × ℤ_q`. If `L ≥ m` and `L ≥ n d*`, then
both `Law(M_{n,k,m}, U_n)` and `Law(M_{n,k,m}, E_m(U_n))` are uniform inside every cell: given
the letters, `U_n` is Haar-uniform on the class of `B_n` modulo `q^{S_n}` and `E_m(U_n)` is
uniform on a class modulo `q^m`. Hence the total variation is at most the sum over the cells of
the differences of the two cell masses (`Table.markedTV_le_sum_cells`).

* `cyl`: the cylinder `{x : x ≡ c mod q^M}`; `haar_cyl`: its Haar mass is `q^{-M}`.
* `measure_inter_cyl`: a finite measure whose cylinder masses scale like Haar inside a
  level-`L` cylinder agrees there with a multiple of Haar.
* `haar_affine_cyl`, `digitsLaw_refresh_cyl`: the cylinder masses of `x₀ + q^S R` (Haar `R`)
  and of `E_m(u)` (fresh digits).
* `abs_sub_le_sum_cells`: the total variation bound for two cell-uniform measures.
* `Table.markedTV_le_sum_cells`: the reduction of `Table.markedTV` to a finite sum.
* `Table.markedLaw_cell_eq`, `Table.refreshedLaw_cell_eq`: the two cell masses as sums over
  the words of length `n`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The reduction map at level `M`. -/
local notation:max "𝓔" q:max => AdicCompletion.eval (Ideal.span {((q : ℕ) : ℤ)}) ℤ

section Cells
variable {q : ℕ}

/-- The cylinder `{x ∈ ℤ_q : x ≡ c mod q^M}`. -/
def cyl (q M : ℕ) (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) :
    Set (QAdic q) :=
  {x | 𝓔 q M x = c}

theorem measurableSet_cyl (M : ℕ) (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) :
    MeasurableSet (cyl q M c) :=
  measurableSet_eval_eq M c

/-- One integer represents `y` at every level up to `M`; used to compute levels of `q^S y`. -/
theorem exists_eval_eq_mk (y : QAdic q) (M : ℕ) :
    ∃ a : ℤ, ∀ l ≤ M, 𝓔 q l y = Submodule.Quotient.mk a := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (𝓔 q M y)
  refine ⟨a, fun l hl => ?_⟩
  have h : 𝓔 q M y = 𝓔 q M (a : QAdic q) := ha.symm
  exact eval_eq_of_le hl h

/-- Level `0` carries no information; used to write `univ` as a cylinder. -/
theorem eval_zero_eq (x y : QAdic q) : 𝓔 q 0 x = 𝓔 q 0 y := by
  obtain ⟨a, ha⟩ := exists_eval_eq_mk x 0
  obtain ⟨b, hb⟩ := exists_eval_eq_mk y 0
  rw [ha 0 le_rfl, hb 0 le_rfl, mk_eq_mk_iff, pow_zero]
  exact one_dvd _

/-- Multiplication by `q^S` read at one level, for the cylinders of `x₀ + q^S R`. -/
theorem eval_qpow_mul {M S : ℕ} {y : QAdic q} {a : ℤ} (h : 𝓔 q M y = Submodule.Quotient.mk a) :
    𝓔 q M ((q : QAdic q) ^ S * y) = Submodule.Quotient.mk ((q : ℤ) ^ S * a) := by
  have hc : (q : QAdic q) ^ S * y = ((q : ℤ) ^ S : ℤ) • y := by
    rw [zsmul_eq_mul]; push_cast; rfl
  rw [hc]
  have := (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ M).map_smul ((q : ℤ) ^ S)
    (y : AdicCompletion (Ideal.span {(q : ℤ)}) ℤ)
  refine this.trans ?_
  rw [h, ← Submodule.Quotient.mk_smul]
  rfl

/-- Cancelling `q^S`: this makes `R ↦ x₀ + q^S R` carry cylinders to cylinders. -/
theorem eval_qpow_mul_eq_iff (hq : 0 < q) {M S : ℕ} (hSM : S ≤ M) (y y' : QAdic q) :
    𝓔 q M ((q : QAdic q) ^ S * y) = 𝓔 q M ((q : QAdic q) ^ S * y') ↔
      𝓔 q (M - S) y = 𝓔 q (M - S) y' := by
  obtain ⟨a, ha⟩ := exists_eval_eq_mk y M
  obtain ⟨b, hb⟩ := exists_eval_eq_mk y' M
  rw [eval_qpow_mul (ha M le_rfl), eval_qpow_mul (hb M le_rfl), ha (M - S) (by omega),
    hb (M - S) (by omega), mk_eq_mk_iff, mk_eq_mk_iff]
  have hpow : (q : ℤ) ^ M = (q : ℤ) ^ S * (q : ℤ) ^ (M - S) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← mul_sub]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hq.ne'))

/-- Every class of `x₀ + q^S ℤ_q` modulo `q^M` is hit; used for the mass of its cylinders. -/
theorem exists_qpow_mul_eval_eq {M S : ℕ} (hSM : S ≤ M) {x0 y : QAdic q}
    (h : 𝓔 q S y = 𝓔 q S x0) : ∃ R0 : QAdic q, 𝓔 q M (x0 + (q : QAdic q) ^ S * R0) = 𝓔 q M y := by
  obtain ⟨z, hz⟩ := exists_eval_eq_mk (y - x0) M
  have h0 : 𝓔 q S (y - x0) = 0 := by
    change evalAdd q S (y - x0) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  rw [hz S hSM, Submodule.Quotient.mk_eq_zero, mem_level_iff] at h0
  obtain ⟨w, rfl⟩ := h0
  refine ⟨(w : QAdic q), ?_⟩
  change evalAdd q M (x0 + _) = _
  rw [map_add]
  change 𝓔 q M x0 + 𝓔 q M ((q : QAdic q) ^ S * (w : QAdic q)) = 𝓔 q M y
  rw [eval_qpow_mul (eval_intCast (q := q) w M), ← hz M le_rfl]
  change evalAdd q M x0 + evalAdd q M (y - x0) = evalAdd q M y
  rw [← map_add, add_sub_cancel]

/-- The canonical representative in `[0, q^M)` of a class; used for the digits and the cells. -/
theorem mk_toNat_out_emod (hq : 0 < q) {M : ℕ}
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) :
    Submodule.Quotient.mk ((((Quotient.out c : ℤ) % (q : ℤ) ^ M).toNat : ℕ) : ℤ) = c := by
  have hpos : (0 : ℤ) < (q : ℤ) ^ M := by positivity
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  calc (Submodule.Quotient.mk ((Quotient.out c : ℤ) % (q : ℤ) ^ M) :
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ))
      = Submodule.Quotient.mk (Quotient.out c) := by
        rw [mk_eq_mk_iff]
        exact ⟨-((Quotient.out c : ℤ) / (q : ℤ) ^ M), by rw [Int.emod_def]; ring⟩
    _ = c := Quotient.out_eq _

/-- The representatives of the cells lie in `[0, q^M)`. -/
theorem toNat_out_emod_lt (hq : 0 < q) {M : ℕ}
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) :
    ((Quotient.out c : ℤ) % (q : ℤ) ^ M).toNat < q ^ M := by
  have hpos : (0 : ℤ) < (q : ℤ) ^ M := by positivity
  have h : ((((Quotient.out c : ℤ) % (q : ℤ) ^ M).toNat : ℕ) : ℤ) < ((q ^ M : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    push_cast
    exact Int.emod_lt_of_pos _ hpos
  exact_mod_cast h

/-- The digits below `j` add up to the canonical representative modulo `q^j`; this gives
`eval_fromDigits_digit`. -/
theorem sum_digit_eq (hq : 0 < q) (x : QAdic q) (j : ℕ) :
    ∑ i ∈ Finset.range j, digit q x i * q ^ i =
      ((Quotient.out (𝓔 q j x) : ℤ) % (q : ℤ) ^ j).toNat := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    set A : ℤ := Quotient.out (𝓔 q (j + 1) x)
    set B : ℤ := Quotient.out (𝓔 q j x)
    set N := (A % (q : ℤ) ^ (j + 1)).toNat
    have hd : digit q x j = N / q ^ j := rfl
    have hAB : (q : ℤ) ^ j ∣ B - A := by
      have h1 : (Submodule.Quotient.mk B : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ j • ⊤ :
          Submodule ℤ ℤ)) = 𝓔 q j x := Quotient.out_eq _
      have h2 : 𝓔 q (j + 1) x = 𝓔 q (j + 1) (A : QAdic q) := (Quotient.out_eq _).symm
      have h3 := eval_eq_of_le (Nat.le_succ j) h2
      rw [← mk_eq_mk_iff, h1]
      exact h3
    have hpos : ∀ l, (0 : ℤ) < (q : ℤ) ^ l := fun l => by positivity
    have hm : N % q ^ j = (B % (q : ℤ) ^ j).toNat := by
      have key : ((N % q ^ j : ℕ) : ℤ) = B % (q : ℤ) ^ j := by
        push_cast
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (hpos _).ne'),
          Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ j))]
        exact (Int.modEq_iff_dvd.mpr hAB)
      rw [← key, Int.toNat_natCast]
    rw [hd, ← hm, Nat.mod_add_div' N (q ^ j)]

/-- An element of `ℤ_q` is the sum of its digits, read at every level. -/
theorem eval_fromDigits_digit (hq : 0 < q) (x : QAdic q) (M : ℕ) :
    𝓔 q M (fromDigits q fun i => digit q x i) = 𝓔 q M x := by
  rw [eval_fromDigits, sum_digit_eq hq x M]
  exact mk_toNat_out_emod hq _

/-- Agreement modulo `q^M` is agreement of the first `M` digits. -/
theorem eval_eq_iff_digit (hq : 0 < q) {x y : QAdic q} {M : ℕ} :
    𝓔 q M x = 𝓔 q M y ↔ ∀ i < M, digit q x i = digit q y i := by
  constructor
  · intro h i hi
    exact digit_eq_of_eval_eq (eval_eq_of_le hi h)
  · intro h
    rw [← eval_fromDigits_digit hq x M, ← eval_fromDigits_digit hq y M]
    exact eval_fromDigits_congr h

/-- The Haar mass of a cylinder of level `M` is exactly `q^{-M}`. -/
theorem haar_cyl (hq : 0 < q) (M : ℕ) (x : QAdic q) :
    haar q (cyl q M (𝓔 q M x)) = ((q : ℝ≥0∞) ^ M)⁻¹ := by
  refine le_antisymm (haar_cylinder_le hq M _) ?_
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let a₀ : ℕ → Fin q := fun i => ⟨digit q x i, digit_lt hq x i⟩
  have hsub : Set.pi (Finset.range M : Set ℕ) (fun i => {a₀ i}) ⊆
      (fun a : ℕ → Fin q => fromDigits q fun i => (a i : ℕ)) ⁻¹' cyl q M (𝓔 q M x) := by
    intro a ha
    change 𝓔 q M (fromDigits q fun i => (a i : ℕ)) = 𝓔 q M x
    rw [← eval_fromDigits_digit hq x M]
    refine eval_fromDigits_congr fun i hi => ?_
    have h : a i = a₀ i := ha i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    rw [h]
  unfold haar
  rw [Measure.map_apply measurable_fromDigits_fin (measurableSet_cyl M _)]
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  unfold digitsLaw
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin q)))
    (s := Finset.range M) (t := fun i => {a₀ i}) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]

/-- The cylinders form a π-system; one half of the uniqueness argument in
`measure_inter_cyl`. -/
theorem isPiSystem_cyl : IsPiSystem {s : Set (QAdic q) | ∃ M c, s = cyl q M c} := by
  rintro _ ⟨M, c, rfl⟩ _ ⟨M', c', rfl⟩ ⟨y, hy, hy'⟩
  have hy1 : 𝓔 q M y = c := hy
  have hy2 : 𝓔 q M' y = c' := hy'
  rcases le_total M M' with h | h
  · refine ⟨M', c', Set.ext fun z => ⟨fun hz => hz.2, fun hz => ⟨?_, hz⟩⟩⟩
    have hz' : 𝓔 q M' z = c' := hz
    exact (eval_eq_of_le h (hz'.trans hy2.symm)).trans hy1
  · refine ⟨M, c, Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩⟩
    have hz' : 𝓔 q M z = c := hz
    exact (eval_eq_of_le h (hz'.trans hy1.symm)).trans hy2

/-- The cylinders generate the Borel σ-algebra; the other half of the uniqueness argument in
`measure_inter_cyl`. -/
theorem measurableSpace_eq_generateFrom_cyl :
    (inferInstance : MeasurableSpace (QAdic q)) =
      MeasurableSpace.generateFrom {s | ∃ M c, s = cyl q M c} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have h := @measurable_qadic q (QAdic q)
      (MeasurableSpace.generateFrom {s | ∃ M c, s = cyl q M c}) id
      (fun l c => MeasurableSpace.measurableSet_generateFrom ⟨l, c, rfl⟩)
    exact fun s hs => h hs
  · rintro _ ⟨M, c, rfl⟩
    exact measurableSet_cyl M c

/-- `q^{-a}` splits along `a ≤ b ≤ c`; used to compare cylinder masses at two levels. -/
theorem inv_pow_sub_mul (r : ℝ≥0∞) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (r ^ (c - a))⁻¹ = (r ^ (b - a))⁻¹ * (r ^ (c - b))⁻¹ := by
  rw [ENNReal.inv_pow, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  congr 1
  omega

/-- **Cell uniformity.** Let `ρ` be a finite measure on `ℤ_q` and `C` the class of `x` modulo
`q^L`. If for every `M ≥ L` each level-`M` cylinder inside `C` has `ρ`-mass `q^{-(M-L)} ρ(C)`,
then `ρ(E ∩ C) = ρ(C) · q^L · haar(E ∩ C)` for every measurable `E`. -/
theorem measure_inter_cyl (hq : 0 < q) (ρ : Measure (QAdic q)) [IsFiniteMeasure ρ] (L : ℕ)
    (x : QAdic q)
    (h : ∀ M, L ≤ M → ∀ y : QAdic q, 𝓔 q L y = 𝓔 q L x →
      ρ (cyl q M (𝓔 q M y)) = ρ (cyl q L (𝓔 q L x)) * ((q : ℝ≥0∞) ^ (M - L))⁻¹)
    {E : Set (QAdic q)} (hE : MeasurableSet E) :
    ρ (E ∩ cyl q L (𝓔 q L x)) =
      ρ (cyl q L (𝓔 q L x)) * ((q : ℝ≥0∞) ^ L * haar q (E ∩ cyl q L (𝓔 q L x))) := by
  have := isProbabilityMeasure_haar hq
  have hqL : (q : ℝ≥0∞) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have hqL' : (q : ℝ≥0∞) ^ L ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  have hcyl : ∀ s ∈ {s : Set (QAdic q) | ∃ M c, s = cyl q M c},
      ρ.restrict (cyl q L (𝓔 q L x)) s = ((ρ (cyl q L (𝓔 q L x)) * (q : ℝ≥0∞) ^ L) •
        (haar q).restrict (cyl q L (𝓔 q L x))) s := by
    rintro _ ⟨M, c, rfl⟩
    rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_cyl M c),
      Measure.restrict_apply (measurableSet_cyl M c), smul_eq_mul (α := ℝ≥0∞)]
    rcases (cyl q M c ∩ cyl q L (𝓔 q L x)).eq_empty_or_nonempty with he | ⟨y, hyM, hyL⟩
    · rw [he, measure_empty, measure_empty, mul_zero]
    have hyM' : 𝓔 q M y = c := hyM
    have hyL' : 𝓔 q L y = 𝓔 q L x := hyL
    rcases le_total M L with hML | hLM
    · have he : cyl q M c ∩ cyl q L (𝓔 q L x) = cyl q L (𝓔 q L x) :=
        Set.inter_eq_right.mpr fun z hz =>
          (eval_eq_of_le hML ((show 𝓔 q L z = 𝓔 q L x from hz).trans hyL'.symm)).trans hyM'
      rw [he, haar_cyl hq L x, mul_assoc, ENNReal.mul_inv_cancel hqL hqL', mul_one]
    · have he : cyl q M c ∩ cyl q L (𝓔 q L x) = cyl q M (𝓔 q M y) := by
        rw [hyM']
        exact Set.inter_eq_left.mpr fun z hz =>
          (eval_eq_of_le hLM ((show 𝓔 q M z = c from hz).trans hyM'.symm)).trans hyL'
      rw [he, haar_cyl hq M y, h M hLM y hyL', mul_assoc]
      congr 1
      have hs := inv_pow_sub_mul (q : ℝ≥0∞) (Nat.zero_le L) hLM
      rw [Nat.sub_zero, Nat.sub_zero] at hs
      rw [hs, ← mul_assoc, ENNReal.mul_inv_cancel hqL hqL', one_mul]
  have key : ρ.restrict (cyl q L (𝓔 q L x)) = (ρ (cyl q L (𝓔 q L x)) * (q : ℝ≥0∞) ^ L) •
      (haar q).restrict (cyl q L (𝓔 q L x)) := by
    refine ext_of_generate_finite _ measurableSpace_eq_generateFrom_cyl isPiSystem_cyl
      hcyl ?_
    have hu : (Set.univ : Set (QAdic q)) = cyl q 0 (𝓔 q 0 x) :=
      (Set.eq_univ_of_forall fun z => eval_zero_eq z x).symm
    rw [hu]
    exact hcyl _ ⟨0, _, rfl⟩
  have hk := congrArg (fun ν : Measure (QAdic q) => ν E) key
  simp only [Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul (α := ℝ≥0∞)] at hk
  rw [hk, mul_assoc]

open Classical in
/-- Step U1: the cylinder masses of `x₀ + q^S R` for a Haar `R`. -/
theorem haar_affine_cyl (hq : 0 < q) {S M : ℕ} (hSM : S ≤ M) (x0 y : QAdic q) :
    haar q {R : QAdic q | 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y} =
      if 𝓔 q S y = 𝓔 q S x0 then ((q : ℝ≥0∞) ^ (M - S))⁻¹ else 0 := by
  split_ifs with hy
  · obtain ⟨R0, hR0⟩ := exists_qpow_mul_eval_eq hSM hy
    have hset : {R : QAdic q | 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y} =
        cyl q (M - S) (𝓔 q (M - S) R0) := by
      ext R
      change 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y ↔ 𝓔 q (M - S) R = 𝓔 q (M - S) R0
      rw [← hR0, ← eval_qpow_mul_eq_iff hq hSM]
      change evalAdd q M (x0 + (q : QAdic q) ^ S * R) = evalAdd q M (x0 + (q : QAdic q) ^ S * R0)
        ↔ evalAdd q M ((q : QAdic q) ^ S * R) = evalAdd q M ((q : QAdic q) ^ S * R0)
      rw [map_add, map_add, add_right_inj]
    rw [hset, haar_cyl hq]
  · have he : {R : QAdic q | 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR => hy ?_
    · rw [he, measure_empty]
    have h1 := eval_eq_of_le hSM (show 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y from hR)
    have h2 : 𝓔 q S (x0 + (q : QAdic q) ^ S * R) = 𝓔 q S x0 := by
      change evalAdd q S (x0 + _) = evalAdd q S x0
      rw [map_add, evalAdd_qpow_mul_eq_zero le_rfl, add_zero]
    exact h1.symm.trans h2

/-- Needed to push the Haar law through `R ↦ x₀ + q^S R`. -/
theorem measurable_affine (x0 : QAdic q) (S : ℕ) :
    Measurable fun R : QAdic q => x0 + (q : QAdic q) ^ S * R := by
  refine measurable_qadic fun l c => ?_
  have := countable_level (q := q) l
  have h := measurableSet_preimage_of_fibres (fun R : QAdic q => 𝓔 q l R)
    (fun d => measurableSet_eval_eq l d) {d | 𝓔 q l x0 + ((q : ℤ) ^ S) • d = c}
  convert h using 1
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  obtain ⟨a, ha⟩ := exists_eval_eq_mk R l
  have hR : 𝓔 q l (x0 + (q : QAdic q) ^ S * R) = 𝓔 q l x0 + ((q : ℤ) ^ S) • 𝓔 q l R := by
    change evalAdd q l (x0 + _) = _
    rw [map_add]
    change 𝓔 q l x0 + 𝓔 q l ((q : QAdic q) ^ S * R) = _
    rw [eval_qpow_mul (ha l le_rfl), ha l le_rfl, ← Submodule.Quotient.mk_smul]
    rfl
  rw [hR]

/-- The Haar law of `x₀ + q^S R` is uniform inside every class modulo `q^L` with `L ≥ S`;
the per-letters step for `Law(M_{n,k,m}, U_n)`. -/
theorem haar_affine_inter_cyl (hq : 0 < q) {S L : ℕ} (hSL : S ≤ L) (x0 x : QAdic q)
    {E : Set (QAdic q)} (hE : MeasurableSet E) :
    haar q ((fun R : QAdic q => x0 + (q : QAdic q) ^ S * R) ⁻¹' (E ∩ cyl q L (𝓔 q L x))) =
      haar q ((fun R : QAdic q => x0 + (q : QAdic q) ^ S * R) ⁻¹' cyl q L (𝓔 q L x)) *
        ((q : ℝ≥0∞) ^ L * haar q (E ∩ cyl q L (𝓔 q L x))) := by
  have := isProbabilityMeasure_haar hq
  have hφ := measurable_affine x0 S
  have h := measure_inter_cyl hq ((haar q).map fun R : QAdic q => x0 + (q : QAdic q) ^ S * R) L x
    (fun M hLM y hy => ?_) hE
  · rwa [Measure.map_apply hφ (hE.inter (measurableSet_cyl _ _)),
      Measure.map_apply hφ (measurableSet_cyl _ _)] at h
  rw [Measure.map_apply hφ (measurableSet_cyl _ _), Measure.map_apply hφ (measurableSet_cyl _ _)]
  change haar q {R : QAdic q | 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y} =
    haar q {R : QAdic q | 𝓔 q L (x0 + (q : QAdic q) ^ S * R) = 𝓔 q L x} * _
  rw [haar_affine_cyl hq (hSL.trans hLM), haar_affine_cyl hq hSL, eval_eq_of_le hSL hy]
  split_ifs
  · exact inv_pow_sub_mul _ hSL hLM
  · rw [zero_mul]

/-- Needed to push the law of the fresh digits through `E_m(u)`. -/
theorem measurable_refresh (hq : 0 < q) (m : ℕ) (u : QAdic q) : Measurable (refresh q m u) := by
  refine measurable_qadic fun l c => ?_
  let ext : (Fin l → Fin q) → ℕ → Fin q :=
    fun w i => if h : i < l then w ⟨i, h⟩ else ⟨0, hq⟩
  have h := measurableSet_preimage_of_fibres (fun (f : ℕ → Fin q) (i : Fin l) => f i)
    (fun w => (Measurable.of_eval fun _ => measurable_pi_apply _) (measurableSet_singleton w))
    {w | 𝓔 q l (refresh q m u (ext w)) = c}
  convert h using 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key := eval_refresh_congr (m := m) (l := l) (u := u) (u' := u) (f := f)
    (f' := ext fun i => f i) rfl (fun i hi => by simp only [ext, hi, ↓reduceDIte])
  exact ⟨fun h => key.symm.trans h, fun h => key.trans h⟩

/-- `E_m(u)` agrees with `u` modulo `q^m`. -/
theorem eval_refresh_self (hq : 0 < q) {m : ℕ} (u : QAdic q) (f : ℕ → Fin q) :
    𝓔 q m (refresh q m u f) = 𝓔 q m u := by
  rw [← eval_fromDigits_digit hq u m]
  unfold refresh
  exact eval_fromDigits_congr fun i hi => by simp only [hi, ↓reduceIte]

open Classical in
/-- Step U2: the cylinder masses of `E_m(u)` under the fresh digits. -/
theorem digitsLaw_refresh_cyl (hq : 0 < q) {m M : ℕ} (hmM : m ≤ M) (u y : QAdic q) :
    digitsLaw q {f | 𝓔 q M (refresh q m u f) = 𝓔 q M y} =
      if 𝓔 q m y = 𝓔 q m u then ((q : ℝ≥0∞) ^ (M - m))⁻¹ else 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  split_ifs with hy
  · have hset : {f : ℕ → Fin q | 𝓔 q M (refresh q m u f) = 𝓔 q M y} =
        Set.pi (Finset.Ico m M : Set ℕ) fun i => {⟨digit q y i, digit_lt hq y i⟩} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico,
        Set.mem_singleton_iff]
      rw [eval_eq_iff_digit hq]
      constructor
      · rintro h i ⟨him, hiM⟩
        apply Fin.ext
        rw [← digit_refresh hq him u f]
        exact h i hiM
      · intro h i hiM
        by_cases him : m ≤ i
        · rw [digit_refresh hq him u f, h i ⟨him, hiM⟩]
        · push Not at him
          rw [digit_eq_of_eval_eq (eval_eq_of_le him (eval_refresh_self hq u f))]
          exact (digit_eq_of_eval_eq (eval_eq_of_le him hy)).symm
    rw [hset]
    unfold digitsLaw
    rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin q)))
      (s := Finset.Ico m M) (t := fun i => {⟨digit q y i, digit_lt hq y i⟩})
      (fun _ _ => MeasurableSet.of_discrete)]
    simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    rw [Finset.prod_const, Nat.card_Ico, ENNReal.inv_pow, one_div]
  · have he : {f : ℕ → Fin q | 𝓔 q M (refresh q m u f) = 𝓔 q M y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf =>
        hy ((eval_eq_of_le hmM hf).symm.trans (eval_refresh_self hq u f))
    rw [he, measure_empty]

/-- The law of `E_m(u)` is uniform inside every class modulo `q^L` with `L ≥ m`; the
per-`(J, R)` step for `Law(M_{n,k,m}, E_m(U_n))`. -/
theorem digitsLaw_refresh_inter_cyl (hq : 0 < q) {m L : ℕ} (hmL : m ≤ L) (u x : QAdic q)
    {E : Set (QAdic q)} (hE : MeasurableSet E) :
    digitsLaw q (refresh q m u ⁻¹' (E ∩ cyl q L (𝓔 q L x))) =
      digitsLaw q (refresh q m u ⁻¹' cyl q L (𝓔 q L x)) *
        ((q : ℝ≥0∞) ^ L * haar q (E ∩ cyl q L (𝓔 q L x))) := by
  have := isProbabilityMeasure_digitsLaw hq
  have hφ := measurable_refresh hq m u
  have h := measure_inter_cyl hq ((digitsLaw q).map (refresh q m u)) L x
    (fun M hLM y hy => ?_) hE
  · rwa [Measure.map_apply hφ (hE.inter (measurableSet_cyl _ _)),
      Measure.map_apply hφ (measurableSet_cyl _ _)] at h
  rw [Measure.map_apply hφ (measurableSet_cyl _ _), Measure.map_apply hφ (measurableSet_cyl _ _)]
  change digitsLaw q {f | 𝓔 q M (refresh q m u f) = 𝓔 q M y} =
    digitsLaw q {f | 𝓔 q L (refresh q m u f) = 𝓔 q L x} * _
  rw [digitsLaw_refresh_cyl hq (hmL.trans hLM), digitsLaw_refresh_cyl hq hmL,
    eval_eq_of_le hmL hy]
  split_ifs
  · exact inv_pow_sub_mul _ hmL hLM
  · rw [zero_mul]

/-- Distinct representatives in `[0, q^L)` give disjoint cells. -/
theorem natCast_eq_of_eval_eq {L z z' : ℕ} (hz : z < q ^ L) (hz' : z' < q ^ L)
    (h : 𝓔 q L (z : QAdic q) = 𝓔 q L (z' : QAdic q)) : z = z' := by
  rw [eval_natCast, eval_natCast, mk_eq_mk_iff] at h
  have h2 : (z' : ℤ) % (q : ℤ) ^ L = (z : ℤ) % (q : ℤ) ^ L := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hz'),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hz)] at h2
  exact_mod_cast h2.symm

/-- Slice-wise proportionality passes to a product measure; used twice per law. -/
theorem prod_apply_eq_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {s t : Set (α × β)} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (w : ℝ≥0∞) (h : ∀ a, ν (Prod.mk a ⁻¹' s) = ν (Prod.mk a ⁻¹' t) * w) :
    μ.prod ν s = μ.prod ν t * w := by
  rw [Measure.prod_apply hs, Measure.prod_apply ht,
    ← lintegral_mul_const w (measurable_measure_prodMk_left ht)]
  exact lintegral_congr h

/-- **The cell bound.** Let `P`, `Q` be finite measures on `K × ℤ_q` that live on `Mk × ℤ_q`
and are uniform inside every cell `{μ} × {x : x ≡ c mod q^L}` (the mass of `A` in a cell is
the cell mass times `q^L haar(A_μ ∩ cell)`). Then `|P(A) - Q(A)|` is at most the sum over the
cells of `|P(cell) - Q(cell)|`, the classes being represented by `z ∈ [0, q^L)`. -/
theorem abs_sub_le_sum_cells (hq : 0 < q) {K : Type*} [MeasurableSpace K]
    [DiscreteMeasurableSpace K] (P Q : Measure (K × QAdic q)) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (L : ℕ) (Mk : Finset K)
    (hP : P (((Mk : Set K) ×ˢ Set.univ)ᶜ) = 0) (hQ : Q (((Mk : Set K) ×ˢ Set.univ)ᶜ) = 0)
    (hPu : ∀ A, MeasurableSet A → ∀ (μ : K) (x : QAdic q), P (A ∩ ({μ} ×ˢ cyl q L (𝓔 q L x))) =
      P ({μ} ×ˢ cyl q L (𝓔 q L x)) * ((q : ℝ≥0∞) ^ L * haar q (Prod.mk μ ⁻¹' A ∩
        cyl q L (𝓔 q L x))))
    (hQu : ∀ A, MeasurableSet A → ∀ (μ : K) (x : QAdic q), Q (A ∩ ({μ} ×ˢ cyl q L (𝓔 q L x))) =
      Q ({μ} ×ˢ cyl q L (𝓔 q L x)) * ((q : ℝ≥0∞) ^ L * haar q (Prod.mk μ ⁻¹' A ∩
        cyl q L (𝓔 q L x))))
    {A : Set (K × QAdic q)} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ ∑ μ ∈ Mk, ∑ z ∈ Finset.range (q ^ L),
      |P.real ({μ} ×ˢ cyl q L (Submodule.Quotient.mk (z : ℤ))) -
        Q.real ({μ} ×ˢ cyl q L (Submodule.Quotient.mk (z : ℤ)))| := by
  classical
  have := isProbabilityMeasure_haar hq
  set I := Mk ×ˢ Finset.range (q ^ L)
  let cell : K × ℕ → Set (K × QAdic q) := fun p => {p.1} ×ˢ cyl q L (𝓔 q L (p.2 : QAdic q))
  have hcell : ∀ p, MeasurableSet (cell p) :=
    fun p => (measurableSet_singleton _).prod (measurableSet_cyl _ _)
  have hdisj : Set.PairwiseDisjoint (↑I) cell := by
    rintro ⟨μ, z⟩ hp ⟨μ', z'⟩ hp' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨a, x⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    apply hne
    have hz := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hz' := Finset.mem_range.mp (Finset.mem_product.mp hp').2
    have e1 : a = μ := ha1
    have e2 : a = μ' := hb1
    have e3 : 𝓔 q L x = 𝓔 q L (z : QAdic q) := ha2
    have e4 : 𝓔 q L x = 𝓔 q L (z' : QAdic q) := hb2
    rw [Prod.mk.injEq]
    exact ⟨e1.symm.trans e2, natCast_eq_of_eval_eq hz hz' (e3.symm.trans e4)⟩
  have hunion : ∀ B, ⋃ p ∈ I, B ∩ cell p = B ∩ ((Mk : Set K) ×ˢ Set.univ) := by
    intro B
    ext ⟨a, x⟩
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      exists_prop, cell, I, Finset.mem_coe]
    constructor
    · rintro ⟨p, hp, hB, h1, -⟩
      have e1 : a = p.1 := h1
      exact ⟨hB, e1 ▸ (Finset.mem_product.mp hp).1⟩
    · rintro ⟨hB, ha⟩
      let c := 𝓔 q L x
      refine ⟨(a, ((Quotient.out c : ℤ) % (q : ℤ) ^ L).toNat), Finset.mem_product.mpr
        ⟨ha, Finset.mem_range.mpr (toNat_out_emod_lt hq c)⟩, hB, rfl, ?_⟩
      exact (mk_toNat_out_emod hq c).symm
  have hsum : ∀ (R : Measure (K × QAdic q)) [IsFiniteMeasure R],
      R (((Mk : Set K) ×ˢ Set.univ)ᶜ) = 0 → ∀ B, MeasurableSet B →
        R.real B = ∑ p ∈ I, R.real (B ∩ cell p) := by
    intro R _ hR B hB
    rw [← measureReal_biUnion_finset (hdisj.mono fun p => Set.inter_subset_right)
      (fun p _ => hB.inter (hcell p)) (fun p _ => measure_ne_top R _), hunion B,
      measureReal_def, measureReal_def, measure_inter_conull hR]
  have hw : ∀ (R : Measure (K × QAdic q)),
      (∀ (μ : K) (x : QAdic q), R (A ∩ ({μ} ×ˢ cyl q L (𝓔 q L x))) =
      R ({μ} ×ˢ cyl q L (𝓔 q L x)) * ((q : ℝ≥0∞) ^ L * haar q (Prod.mk μ ⁻¹' A ∩
        cyl q L (𝓔 q L x)))) → ∀ p, R.real (A ∩ cell p) = R.real (cell p) *
          ((q : ℝ≥0∞) ^ L * haar q (Prod.mk p.1 ⁻¹' A ∩ cyl q L (𝓔 q L (p.2 : QAdic q)))).toReal :=
    fun R hR p => by simp only [cell, measureReal_def]; rw [hR, ENNReal.toReal_mul]
  have hle : ∀ p : K × ℕ, ((q : ℝ≥0∞) ^ L *
      haar q (Prod.mk p.1 ⁻¹' A ∩ cyl q L (𝓔 q L (p.2 : QAdic q)))).toReal ≤ 1 := by
    intro p
    have hqL : (q : ℝ≥0∞) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
    have hqL' : (q : ℝ≥0∞) ^ L ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
    have h1 : (q : ℝ≥0∞) ^ L * haar q (Prod.mk p.1 ⁻¹' A ∩ cyl q L (𝓔 q L (p.2 : QAdic q))) ≤
        1 := by
      calc _ ≤ (q : ℝ≥0∞) ^ L * haar q (cyl q L (𝓔 q L (p.2 : QAdic q))) :=
            by gcongr; exact Set.inter_subset_right
        _ = 1 := by rw [haar_cyl hq, ENNReal.mul_inv_cancel hqL hqL']
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  rw [hsum P hP A hA, hsum Q hQ A hA, ← Finset.sum_sub_distrib]
  calc |∑ p ∈ I, (P.real (A ∩ cell p) - Q.real (A ∩ cell p))|
      ≤ ∑ p ∈ I, |P.real (A ∩ cell p) - Q.real (A ∩ cell p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ I, |P.real (cell p) - Q.real (cell p)| := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hw P (hPu A hA) p, hw Q (hQu A hA) p, ← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((abs_of_nonneg ENNReal.toReal_nonneg).symm ▸ hle p)
    _ = _ := by
        rw [Finset.sum_product]
        rfl

open Classical in
/-- The cylinder masses of `x₀ + q^S R` at any level `M`, also below `S`; used for the cell
masses of `Law(M_{n,k,m}, E_m(U_n))`, whose level `m` may lie below `S_n`. -/
theorem haar_affine_cyl_min (hq : 0 < q) {S M N : ℕ} (hN : N = min S M) (x0 y : QAdic q) :
    haar q {R : QAdic q | 𝓔 q M (x0 + (q : QAdic q) ^ S * R) = 𝓔 q M y} =
      if 𝓔 q N y = 𝓔 q N x0 then ((q : ℝ≥0∞) ^ (M - N))⁻¹ else 0 := by
  rcases le_total S M with h | h
  · obtain rfl : N = S := hN.trans (min_eq_left h)
    exact haar_affine_cyl hq h x0 y
  · obtain rfl : N = M := hN.trans (min_eq_right h)
    have := isProbabilityMeasure_haar hq
    have hc : ∀ R : QAdic q, 𝓔 q N (x0 + (q : QAdic q) ^ S * R) = 𝓔 q N x0 := fun R => by
      change evalAdd q N (x0 + _) = evalAdd q N x0
      rw [map_add, evalAdd_qpow_mul_eq_zero h, add_zero]
    rw [Nat.sub_self, pow_zero, inv_one]
    split_ifs with hy
    · have he : {R : QAdic q | 𝓔 q N (x0 + (q : QAdic q) ^ S * R) = 𝓔 q N y} = Set.univ :=
        Set.eq_univ_of_forall fun R => (hc R).trans hy.symm
      rw [he, measure_univ]
    · have he : {R : QAdic q | 𝓔 q N (x0 + (q : QAdic q) ^ S * R) = 𝓔 q N y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun R hR =>
          hy ((show 𝓔 q N (x0 + (q : QAdic q) ^ S * R) = 𝓔 q N y from hR).symm.trans (hc R))
      rw [he, measure_empty]

end Cells

namespace Table

variable (F : Table)

/-- `S_n ≤ n d*`, so a level `L ≥ n d*` lies above the class of `B_n` modulo `q^{S_n}`. -/
theorem expSum_le_mul_dstar (n : ℕ) (J : ℕ → Fin F.p) : F.expSum n J ≤ n * F.dstar := by
  unfold expSum
  calc ∑ i ∈ Finset.range n, F.d (J i) ≤ ∑ _i ∈ Finset.range n, F.dstar :=
        Finset.sum_le_sum fun i _ => Finset.le_sup (f := F.d) (Finset.mem_univ _)
    _ = n * F.dstar := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- `Law(M_{n,k,m}, U_n)` is uniform inside every cell of level `L ≥ n d*`: the mass of `A` in
the cell `{μ} × {x : x ≡ x₀ mod q^L}` is the cell mass times `q^L haar(A_μ ∩ cell)`. -/
theorem markedLaw_inter_cell (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ}
    (hnL : n * F.dstar ≤ L) {A : Set (Marks F.p k × QAdic F.q)} (hA : MeasurableSet A)
    (μ : Marks F.p k) (x : QAdic F.q) :
    F.markedLaw k δ n m (A ∩ ({μ} ×ˢ cyl F.q L (𝓔 F.q L x))) =
      F.markedLaw k δ n m ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) *
        ((F.q : ℝ≥0∞) ^ L * haar F.q (Prod.mk μ ⁻¹' A ∩ cyl F.q L (𝓔 F.q L x))) := by
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  have hcell : MeasurableSet ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) :=
    (measurableSet_singleton μ).prod (measurableSet_cyl _ _)
  have hg := F.measurable_markedMap k δ n m
  have hAμ : MeasurableSet (Prod.mk μ ⁻¹' A) := measurable_prodMk_left hA
  unfold markedLaw
  rw [Measure.map_apply hg (hA.inter hcell), Measure.map_apply hg hcell]
  unfold erasureSpace
  refine prod_apply_eq_mul _ _ (hg (hA.inter hcell)) (hg hcell) _ fun J => ?_
  have e : ∀ T : Set (Marks F.p k × QAdic F.q), Prod.mk J ⁻¹'
      ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        (F.marks k δ n m ω.1, F.U n ω.1 ω.2.1)) ⁻¹' T) =
      ((fun R => F.U n J R) ⁻¹' (Prod.mk (F.marks k δ n m J) ⁻¹' T)) ×ˢ Set.univ := by
    intro T; ext ⟨R, f⟩; simp
  rw [e, e, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one]
  by_cases hJ : F.marks k δ n m J = μ
  · subst hJ
    have e1 : Prod.mk (F.marks k δ n m J) ⁻¹' (A ∩ ({F.marks k δ n m J} ×ˢ
        cyl F.q L (𝓔 F.q L x))) = Prod.mk (F.marks k δ n m J) ⁻¹' A ∩ cyl F.q L (𝓔 F.q L x) := by
      ext y; simp
    have e2 : Prod.mk (F.marks k δ n m J) ⁻¹' ({F.marks k δ n m J} ×ˢ
        cyl F.q L (𝓔 F.q L x)) = cyl F.q L (𝓔 F.q L x) := by
      ext y; simp
    rw [e1, e2]
    exact haar_affine_inter_cyl hq ((F.expSum_le_mul_dstar n J).trans hnL) _ x hAμ
  · have e1 : Prod.mk (F.marks k δ n m J) ⁻¹' (A ∩ ({μ} ×ˢ cyl F.q L (𝓔 F.q L x))) = ∅ := by
      ext y; simp [hJ]
    have e2 : Prod.mk (F.marks k δ n m J) ⁻¹' ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) = ∅ := by
      ext y; simp [hJ]
    rw [e1, e2]
    simp

/-- `Law(M_{n,k,m}, E_m(U_n))` is uniform inside every cell of level `L ≥ m`: the mass of `A`
in the cell `{μ} × {x : x ≡ x₀ mod q^L}` is the cell mass times `q^L haar(A_μ ∩ cell)`. -/
theorem refreshedLaw_inter_cell (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ}
    (hmL : m ≤ L) {A : Set (Marks F.p k × QAdic F.q)} (hA : MeasurableSet A)
    (μ : Marks F.p k) (x : QAdic F.q) :
    F.refreshedLaw k δ n m (A ∩ ({μ} ×ˢ cyl F.q L (𝓔 F.q L x))) =
      F.refreshedLaw k δ n m ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) *
        ((F.q : ℝ≥0∞) ^ L * haar F.q (Prod.mk μ ⁻¹' A ∩ cyl F.q L (𝓔 F.q L x))) := by
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  have hcell : MeasurableSet ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) :=
    (measurableSet_singleton μ).prod (measurableSet_cyl _ _)
  have hg := F.measurable_refreshedMap hq k δ n m
  have hAμ : MeasurableSet (Prod.mk μ ⁻¹' A) := measurable_prodMk_left hA
  unfold refreshedLaw
  rw [Measure.map_apply hg (hA.inter hcell), Measure.map_apply hg hcell]
  unfold erasureSpace
  refine prod_apply_eq_mul _ _ (hg (hA.inter hcell)) (hg hcell) _ fun J => ?_
  refine prod_apply_eq_mul _ _ (measurable_prodMk_left (hg (hA.inter hcell)))
    (measurable_prodMk_left (hg hcell)) _ fun R => ?_
  have e : ∀ T : Set (Marks F.p k × QAdic F.q), Prod.mk R ⁻¹' (Prod.mk J ⁻¹'
      ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        (F.marks k δ n m ω.1, refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2)) ⁻¹' T)) =
      refresh F.q m (F.U n J R) ⁻¹' (Prod.mk (F.marks k δ n m J) ⁻¹' T) := fun T => rfl
  rw [e, e]
  by_cases hJ : F.marks k δ n m J = μ
  · subst hJ
    have e1 : Prod.mk (F.marks k δ n m J) ⁻¹' (A ∩ ({F.marks k δ n m J} ×ˢ
        cyl F.q L (𝓔 F.q L x))) = Prod.mk (F.marks k δ n m J) ⁻¹' A ∩ cyl F.q L (𝓔 F.q L x) := by
      ext y; simp
    have e2 : Prod.mk (F.marks k δ n m J) ⁻¹' ({F.marks k δ n m J} ×ˢ
        cyl F.q L (𝓔 F.q L x)) = cyl F.q L (𝓔 F.q L x) := by
      ext y; simp
    rw [e1, e2]
    exact digitsLaw_refresh_inter_cyl hq hmL _ x hAμ
  · have e1 : Prod.mk (F.marks k δ n m J) ⁻¹' (A ∩ ({μ} ×ˢ cyl F.q L (𝓔 F.q L x))) = ∅ := by
      ext y; simp [hJ]
    have e2 : Prod.mk (F.marks k δ n m J) ⁻¹' ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) = ∅ := by
      ext y; simp [hJ]
    rw [e1, e2]
    simp

/-- **The marked total variation is a finite sum over cells.** Let `L ≥ m` and `L ≥ n d*`, and
let `Mk` be a finite set of marks containing every value of `M_{n,k,m}`. Then
`TV(Law(M_{n,k,m}, U_n), Law(M_{n,k,m}, E_m(U_n)))` is at most the sum, over the marks `μ ∈ Mk`
and the classes `z mod q^L` (`0 ≤ z < q^L`), of the absolute differences of the masses that the
two laws give to the cell `{μ} × {x : x ≡ z mod q^L}`. -/
theorem markedTV_le_sum_cells (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ} (hmL : m ≤ L)
    (hnL : n * F.dstar ≤ L) (Mk : Finset (Marks F.p k)) (hMk : ∀ J, F.marks k δ n m J ∈ Mk) :
    F.markedTV k δ n m ≤ ∑ μ ∈ Mk, ∑ z ∈ Finset.range (F.q ^ L),
      |(F.markedLaw k δ n m).real ({μ} ×ˢ {x | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L x =
          Submodule.Quotient.mk (z : ℤ)}) -
        (F.refreshedLaw k δ n m).real ({μ} ×ˢ
          {x | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L x =
            Submodule.Quotient.mk (z : ℤ)})| := by
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := F.isProbabilityMeasure_erasureSpace hq
  have : IsFiniteMeasure (F.markedLaw k δ n m) := by unfold markedLaw; infer_instance
  have : IsFiniteMeasure (F.refreshedLaw k δ n m) := by unfold refreshedLaw; infer_instance
  have hS : MeasurableSet (((Mk : Set (Marks F.p k)) ×ˢ (Set.univ : Set (QAdic F.q)))ᶜ) :=
    (MeasurableSet.of_discrete.prod MeasurableSet.univ).compl
  have hP0 : F.markedLaw k δ n m (((Mk : Set (Marks F.p k)) ×ˢ Set.univ)ᶜ) = 0 := by
    unfold markedLaw
    rw [Measure.map_apply (F.measurable_markedMap k δ n m) hS]
    exact measure_mono_null (fun ω hω => (hω ⟨hMk ω.1, trivial⟩).elim) measure_empty
  have hQ0 : F.refreshedLaw k δ n m (((Mk : Set (Marks F.p k)) ×ˢ Set.univ)ᶜ) = 0 := by
    unfold refreshedLaw
    rw [Measure.map_apply (F.measurable_refreshedMap hq k δ n m) hS]
    exact measure_mono_null (fun ω hω => (hω ⟨hMk ω.1, trivial⟩).elim) measure_empty
  have : Nonempty {s : Set (Marks F.p k × QAdic F.q) // MeasurableSet s} :=
    ⟨⟨∅, MeasurableSet.empty⟩⟩
  unfold markedTV tvSup
  refine ciSup_le fun s => ?_
  exact abs_sub_le_sum_cells hq _ _ L Mk hP0 hQ0
    (fun A hA μ x => F.markedLaw_inter_cell hq hnL hA μ x)
    (fun A hA μ x => F.refreshedLaw_inter_cell hq hmL hA μ x) s.2

/-- The first `n` letters form a uniform word: each word has probability `p^{-n}`. -/
theorem letters_restrict_eq (n : ℕ) (w : Fin n → Fin F.p) :
    F.letters ((fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w}) = ((F.p : ℝ≥0∞) ^ n)⁻¹ := by
  have : (fun (J : ℕ → Fin F.p) (i : Fin n) => J i) ⁻¹' {w} =
      Set.pi (Finset.range n : Set ℕ) fun i => {F.extendWord w i} := by
    ext J
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · rintro rfl i hi; simp [extendWord, hi]
    · intro h; funext i; have := h i i.2; simpa [extendWord] using this
  rw [this]
  unfold letters
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin F.p)))
    (s := Finset.range n) (t := fun i => {F.extendWord w i})
    (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]

/-- An integral over the letters of a function of the first `n` letters is an average over the
words of length `n`; used for both cell formulas. -/
theorem lintegral_letters_eq_sum (n : ℕ) (G : (ℕ → Fin F.p) → ℝ≥0∞)
    (hG : ∀ J J', (∀ i < n, J i = J' i) → G J = G J') :
    ∫⁻ J, G J ∂F.letters = ∑ w : Fin n → Fin F.p, G (F.extendWord w) * ((F.p : ℝ≥0∞) ^ n)⁻¹ := by
  rw [lintegral_congr fun J => hG J (F.extendWord fun i : Fin n => J i)
    fun i hi => (F.extendWord_restrict J i hi).symm]
  rw [← lintegral_map (f := fun w : Fin n → Fin F.p => G (F.extendWord w))
    (measurable_of_finite _) (F.measurable_restrict n), lintegral_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.map_apply (F.measurable_restrict n) (measurableSet_singleton w),
    F.letters_restrict_eq]

/-- `Law(M_{n,k,m}, U_n)` by Fubini over the letters (the fresh digits play no role). -/
theorem markedLaw_apply {k : ℕ} {δ : ℝ} {n m : ℕ} (hq : 0 < F.q)
    {T : Set (Marks F.p k × QAdic F.q)} (hT : MeasurableSet T) :
    F.markedLaw k δ n m T = ∫⁻ J, haar F.q ((fun R => F.U n J R) ⁻¹'
      (Prod.mk (F.marks k δ n m J) ⁻¹' T)) ∂F.letters := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  have hg := F.measurable_markedMap k δ n m
  unfold markedLaw
  rw [Measure.map_apply hg hT]
  unfold erasureSpace
  rw [Measure.prod_apply (hg hT)]
  refine lintegral_congr fun J => ?_
  have e : Prod.mk J ⁻¹' ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        (F.marks k δ n m ω.1, F.U n ω.1 ω.2.1)) ⁻¹' T) =
      ((fun R => F.U n J R) ⁻¹' (Prod.mk (F.marks k δ n m J) ⁻¹' T)) ×ˢ Set.univ := by
    ext ⟨R, f⟩; simp
  rw [e, Measure.prod_prod, measure_univ, mul_one]

/-- `Law(M_{n,k,m}, E_m(U_n))` by Fubini over the letters and `R`. -/
theorem refreshedLaw_apply {k : ℕ} {δ : ℝ} {n m : ℕ} (hq : 0 < F.q)
    {T : Set (Marks F.p k × QAdic F.q)} (hT : MeasurableSet T) :
    F.refreshedLaw k δ n m T = ∫⁻ J, ∫⁻ R, digitsLaw F.q (refresh F.q m (F.U n J R) ⁻¹'
      (Prod.mk (F.marks k δ n m J) ⁻¹' T)) ∂haar F.q ∂F.letters := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  have hg := F.measurable_refreshedMap hq k δ n m
  unfold refreshedLaw
  rw [Measure.map_apply hg hT]
  unfold erasureSpace
  rw [Measure.prod_apply (hg hT)]
  exact lintegral_congr fun J => Measure.prod_apply (measurable_prodMk_left (hg hT))

/-- `U_n` depends only on the first `n` letters. -/
theorem U_congr {n : ℕ} {J J' : ℕ → Fin F.p} (h : ∀ i < n, J i = J' i) (R : QAdic F.q) :
    F.U n J R = F.U n J' R := by
  unfold U
  rw [F.offset_congr h, F.expSum_congr h n le_rfl]

open Classical in
/-- **Cell masses of `Law(M_{n,k,m}, U_n)`.** For `L ≥ n d*`, the cell
`{μ} × {x' : x' ≡ x mod q^L}` has mass `Σ_w p^{-n} q^{-(L - S_n(w))}` over the words `w` of
length `n` with marks `μ` and `B_n(w) ≡ x mod q^{S_n(w)}`. -/
theorem markedLaw_cell_eq (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ} (hnL : n * F.dstar ≤ L)
    (μ : Marks F.p k) (x : QAdic F.q) :
    F.markedLaw k δ n m ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) =
      ∑ w : Fin n → Fin F.p, if F.marks k δ n m (F.extendWord w) = μ ∧
          𝓔 F.q (F.expSum n (F.extendWord w)) x =
            𝓔 F.q (F.expSum n (F.extendWord w)) (F.offset n (F.extendWord w)) then
        ((F.p : ℝ≥0∞) ^ n)⁻¹ * ((F.q : ℝ≥0∞) ^ (L - F.expSum n (F.extendWord w)))⁻¹ else 0 := by
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [F.markedLaw_apply hq ((measurableSet_singleton μ).prod (measurableSet_cyl _ _)),
    F.lintegral_letters_eq_sum n _ fun J J' h => by
      rw [F.marks_congr k δ m h, show (fun R => F.U n J R) = fun R => F.U n J' R from
        funext (F.U_congr h)]]
  refine Finset.sum_congr rfl fun w _ => ?_
  set J' := F.extendWord w
  by_cases hm : F.marks k δ n m J' = μ
  · rw [Set.mk_preimage_prod_right (Set.mem_singleton_iff.mpr hm)]
    change haar F.q {R : QAdic F.q | 𝓔 F.q L (F.offset n J' + (F.q : QAdic F.q) ^
      F.expSum n J' * R) = 𝓔 F.q L x} * _ = _
    rw [haar_affine_cyl hq ((F.expSum_le_mul_dstar n J').trans hnL)]
    simp only [hm, true_and]
    split_ifs
    · rw [mul_comm]
    · rw [zero_mul]
  · rw [Set.mk_preimage_prod_right_eq_empty (fun h => hm (Set.mem_singleton_iff.mp h)),
      Set.preimage_empty, measure_empty, zero_mul]
    simp [hm]

open Classical in
/-- **Cell masses of `Law(M_{n,k,m}, E_m(U_n))`.** For `L ≥ m`, the cell
`{μ} × {x' : x' ≡ x mod q^L}` has mass `Σ_w p^{-n} q^{-(L - min(S_n(w), m))}` over the words
`w` of length `n` with marks `μ` and `B_n(w) ≡ x mod q^{min(S_n(w), m)}`. -/
theorem refreshedLaw_cell_eq (hq : 0 < F.q) {k : ℕ} {δ : ℝ} {n m L : ℕ} (hmL : m ≤ L)
    (μ : Marks F.p k) (x : QAdic F.q) :
    F.refreshedLaw k δ n m ({μ} ×ˢ cyl F.q L (𝓔 F.q L x)) =
      ∑ w : Fin n → Fin F.p, if F.marks k δ n m (F.extendWord w) = μ ∧
          𝓔 F.q (min (F.expSum n (F.extendWord w)) m) x =
            𝓔 F.q (min (F.expSum n (F.extendWord w)) m) (F.offset n (F.extendWord w)) then
        ((F.p : ℝ≥0∞) ^ n)⁻¹ * ((F.q : ℝ≥0∞) ^ (L - min (F.expSum n (F.extendWord w)) m))⁻¹
      else 0 := by
  have : DiscreteMeasurableSpace (Marks F.p k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  rw [F.refreshedLaw_apply hq ((measurableSet_singleton μ).prod (measurableSet_cyl _ _)),
    F.lintegral_letters_eq_sum n _ fun J J' h => by
      rw [F.marks_congr k δ m h]; simp only [F.U_congr h]]
  refine Finset.sum_congr rfl fun w _ => ?_
  set J' := F.extendWord w
  by_cases hm : F.marks k δ n m J' = μ
  · rw [Set.mk_preimage_prod_right (Set.mem_singleton_iff.mpr hm)]
    let Sm : Set (QAdic F.q) := {R : QAdic F.q | 𝓔 F.q m (F.offset n J' + (F.q : QAdic F.q) ^
      F.expSum n J' * R) = 𝓔 F.q m x}
    have hmeas : MeasurableSet Sm :=
      (measurable_affine (F.offset n J') (F.expSum n J')) (measurableSet_cyl m _)
    have hin : ∀ R, digitsLaw F.q (refresh F.q m (F.U n J' R) ⁻¹' cyl F.q L (𝓔 F.q L x)) =
        Sm.indicator (fun _ => ((F.q : ℝ≥0∞) ^ (L - m))⁻¹) R := by
      intro R
      change digitsLaw F.q {f | 𝓔 F.q L (refresh F.q m (F.U n J' R) f) = 𝓔 F.q L x} = _
      rw [digitsLaw_refresh_cyl hq hmL]
      split_ifs with hc
      · exact (Set.indicator_of_mem (s := Sm) (a := R) hc.symm
          (fun _ => ((F.q : ℝ≥0∞) ^ (L - m))⁻¹)).symm
      · exact (Set.indicator_of_notMem (s := Sm) (a := R)
          (fun h => hc (show 𝓔 F.q m (F.U n J' R) = 𝓔 F.q m x from h).symm)
          (fun _ => ((F.q : ℝ≥0∞) ^ (L - m))⁻¹)).symm
    have hS : haar F.q Sm = if 𝓔 F.q (min (F.expSum n J') m) x =
        𝓔 F.q (min (F.expSum n J') m) (F.offset n J') then
          ((F.q : ℝ≥0∞) ^ (m - min (F.expSum n J') m))⁻¹ else 0 :=
      haar_affine_cyl_min hq rfl _ _
    rw [lintegral_congr hin, lintegral_indicator_const hmeas, hS]
    simp only [hm, true_and]
    split_ifs
    · rw [inv_pow_sub_mul _ (min_le_right _ _) hmL]
      ring
    · rw [mul_zero, zero_mul]
  · rw [Set.mk_preimage_prod_right_eq_empty (fun h => hm (Set.mem_singleton_iff.mp h))]
    simp [hm]

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
