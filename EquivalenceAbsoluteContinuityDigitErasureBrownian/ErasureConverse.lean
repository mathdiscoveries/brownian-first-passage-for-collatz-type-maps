/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.Singular
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniform erasure forces a positive drift ((iii) ⇒ (i))

* `measurable_qadic`: a map into `ℤ_q` whose levels have measurable fibres is measurable.
* `Table.measurable_marks`, `Table.measurable_U`, `Table.measurable_refreshU`: the maps behind
  `Table.markedLaw` and `Table.refreshedLaw` are measurable.
* `digitsLaw_refresh_eq_le`: for a fixed `u`, the fresh digits put `E_m(u)` in a given class
  modulo `q^M` with probability at most `q^{-(M-m)}`.
* `Table.drift_pos_of_uniform_erasure`: if `v < 0`, then for a fixed `m` and a large `n` the
  event "`U_n mod q^M` is one of the at most `p^n` classes of `B_n` with `S_n ≥ M`"
  (`M = ⌈κ n⌉`, `log p / log q < κ < μ`) has probability near `1` under `Law(U_n)` and at most
  `p^n q^{m-M}` under `Law(E_m(U_n))`, so the marked total variation stays above `1/2`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section M
variable {q : ℕ}

/-- The measurability criterion for maps into `ℤ_q` used for the laws behind `Table.markedTV`. -/
theorem measurable_qadic {β : Type*} [MeasurableSpace β] {φ : β → QAdic q}
    (h : ∀ l (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)),
      MeasurableSet {b | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ l (φ b) = c}) :
    Measurable φ := by
  let Qt : ∀ n : ℕ, TopologicalSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊥
  have _ : ∀ n : ℕ, DiscreteTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⟨rfl⟩
  let Qm : ∀ n : ℕ, MeasurableSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) := fun _ => ⊤
  have _ : ∀ n : ℕ, BorelSpace
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) :=
    fun _ => ⟨borel_eq_top_of_discrete.symm⟩
  have _ : ∀ n : ℕ, Countable
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) :=
    fun _ => (Submodule.Quotient.mk_surjective _).countable
  have _ : ∀ n : ℕ, SecondCountableTopology
      (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ)) :=
    fun _ => DiscreteTopology.secondCountableTopology_of_countable
  let ev := fun x : QAdic q => fun n : ℕ => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x
  have hev : Measurable (ev ∘ φ) := by
    refine measurable_pi_iff.mpr fun l => measurable_to_countable' fun c => ?_
    exact h l c
  have hb : (instMeasurableSpaceQAdic q) =
      MeasurableSpace.comap ev (borel (∀ n : ℕ,
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ))) := borel_comap
  rw [← BorelSpace.measurable_eq (α := ∀ n : ℕ,
        ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ n • ⊤ : Submodule ℤ ℤ))] at hb
  intro s hs
  rw [hb] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hev ht

/-- Measurability of events defined through one level of `ℤ_q`. -/
theorem measurableSet_preimage_of_fibres {β γ : Type*} [MeasurableSpace β] [Countable γ]
    (g : β → γ) (hg : ∀ c, MeasurableSet (g ⁻¹' {c})) (s : Set γ) :
    MeasurableSet (g ⁻¹' s) := by
  rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion s.to_countable fun c _ => hg c

theorem countable_level (l : ℕ) :
    Countable (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)) :=
  (Submodule.Quotient.mk_surjective _).countable

theorem toNat_emod_lt (hq : 0 < q) (z : ℤ) (i : ℕ) :
    (z % ((q : ℤ) ^ (i + 1))).toNat < q ^ i * q := by
  have h0 : (0 : ℤ) < (q : ℤ) ^ (i + 1) := by positivity
  have h2 := Int.emod_lt_of_pos z h0
  have h1 := Int.emod_nonneg z h0.ne'
  rw [← pow_succ]
  have h3 := (Int.toNat_lt_toNat h0).mpr h2
  have h4 : ((q : ℤ) ^ (i + 1)).toNat = q ^ (i + 1) := by
    rw [← Int.toNat_natCast (q ^ (i + 1))]; push_cast; rfl
  rwa [h4] at h3

/-- Needed to read the digits of `refresh` with `digit_fromDigits`. -/
theorem digit_lt (hq : 0 < q) (x : QAdic q) (i : ℕ) : digit q x i < q := by
  unfold digit
  exact Nat.div_lt_of_lt_mul (toNat_emod_lt hq _ i)

/-- Used for the measurability of `ω ↦ E_m(U_n)`. -/
theorem eval_refresh_congr {m l : ℕ} {u u' : QAdic q} {f f' : ℕ → Fin q}
    (hu : AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ l u =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ l u')
    (hf : ∀ i < l, f i = f' i) :
    AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ l (refresh q m u f) =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ l (refresh q m u' f') := by
  unfold refresh
  refine eval_fromDigits_congr fun i hi => ?_
  split_ifs
  · exact digit_eq_of_eval_eq (eval_eq_of_le (by omega) hu)
  · rw [hf i hi]

/-- Used to bound the probability of a class of `E_m(u)` by the fresh digits alone. -/
theorem digit_refresh (hq : 0 < q) {m i : ℕ} (hi : m ≤ i) (u : QAdic q) (f : ℕ → Fin q) :
    digit q (refresh q m u f) i = f i := by
  unfold refresh
  rw [digit_fromDigits _ (fun j => by split_ifs; exacts [digit_lt hq u j, (f j).2])]
  simp [show ¬ i < m by omega]

/-- The density bound `q^m` of the law of `E_m(u)` on cylinders, used in
`drift_pos_of_uniform_erasure` and for Lemma 8(a). -/
theorem digitsLaw_refresh_eq_le (hq : 0 < q) {m M : ℕ} (u : QAdic q)
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) :
    digitsLaw q {f | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ M (refresh q m u f) = c} ≤
      ((q : ℝ≥0∞) ^ (M - m))⁻¹ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  set A := {f : ℕ → Fin q | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ M (refresh q m u f) = c}
  rcases A.eq_empty_or_nonempty with hA | ⟨f₀, hf₀⟩
  · rw [hA, measure_empty]; exact zero_le
  have hsub : A ⊆ Set.pi (Finset.Ico m M : Set ℕ) fun i => {f₀ i} := by
    intro f hf i hi
    have hi' := Finset.mem_Ico.mp hi
    have he := eval_eq_of_le (by omega : i + 1 ≤ M) (hf.trans hf₀.symm)
    have hd := digit_eq_of_eval_eq he
    rw [digit_refresh hq hi'.1, digit_refresh hq hi'.1] at hd
    exact Fin.ext hd
  refine (measure_mono hsub).trans (le_of_eq ?_)
  unfold digitsLaw
  rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin q)))
    (s := Finset.Ico m M) (t := fun i => {f₀ i}) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  rw [Finset.prod_const, Nat.card_Ico, ENNReal.inv_pow, one_div]

end M
namespace Table

variable (F : Table)

theorem measurable_restrict (n : ℕ) : Measurable fun (J : ℕ → Fin F.p) (i : Fin n) => J i :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_expSum (n : ℕ) : Measurable fun J => F.expSum n J := by
  have : (fun J => F.expSum n J) =
      (fun w : Fin n → Fin F.p => F.expSum n (F.extendWord w)) ∘ (fun J (i : Fin n) => J i) :=
    funext fun J => F.expSum_congr (fun i hi => (F.extendWord_restrict J i hi).symm) n le_rfl
  rw [this]
  exact (measurable_of_finite _).comp (F.measurable_restrict n)

/-- Used for the measurability of the marks. -/
theorem marks_congr (k : ℕ) (δ : ℝ) {n : ℕ} (m : ℕ) {J J' : ℕ → Fin F.p}
    (h : ∀ i < n, J i = J' i) : F.marks k δ n m J = F.marks k δ n m J' := by
  have hs : F.forwardString n J = F.forwardString n J' := by
    unfold forwardString
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => h i i.2)
  unfold marks
  rw [F.expSum_congr h n le_rfl, hs]
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => h i (lt_of_lt_of_le i.2 (min_le_left _ _)))

theorem measurable_marks (k : ℕ) (δ : ℝ) (n m : ℕ) : Measurable (F.marks k δ n m) := by
  have : F.marks k δ n m =
      (fun w : Fin n → Fin F.p => F.marks k δ n m (F.extendWord w)) ∘
        (fun J (i : Fin n) => J i) :=
    funext fun J => F.marks_congr k δ m (fun i hi => (F.extendWord_restrict J i hi).symm)
  rw [this]
  exact (measurable_of_finite _).comp (F.measurable_restrict n)

/-- Used for the measurability of `U_n`. -/
theorem eval_U (n : ℕ) (J : ℕ → Fin F.p) (R : QAdic F.q) (l : ℕ) :
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (F.U n J R) =
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (F.offset n (F.extendWord
        (fun i : Fin n => J i))) +
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l
        ((F.q : QAdic F.q) ^ F.expSum n (F.extendWord (fun i : Fin n => J i))) *
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l R := by
  have h := fun i hi => (F.extendWord_restrict (n := n) J i hi).symm
  unfold U
  rw [F.offset_congr h, F.expSum_congr h n le_rfl]
  set a := F.offset n (F.extendWord fun i : Fin n => J i)
  set b := (F.q : QAdic F.q) ^ F.expSum n (F.extendWord fun i : Fin n => J i)
  change evalAdd F.q l (a + b * R) = evalAdd F.q l a + _
  rw [map_add]
  congr 1

theorem measurable_U (n : ℕ) : Measurable fun x : (ℕ → Fin F.p) × QAdic F.q => F.U n x.1 x.2 := by
  refine measurable_qadic fun l c => ?_
  have := countable_level (q := F.q) l
  let g : (ℕ → Fin F.p) × QAdic F.q → (Fin n → Fin F.p) ×
      (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)) :=
    fun x => (fun i => x.1 i, AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l x.2)
  have hg : ∀ c, MeasurableSet (g ⁻¹' {c}) := by
    rintro ⟨w, y⟩
    have : g ⁻¹' {(w, y)} = ((fun (J : ℕ → Fin F.p) (j : Fin n) => J j) ⁻¹' {w}) ×ˢ
        {x : QAdic F.q | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l x = y} := by
      ext x; simp [g]
    rw [this]
    exact ((F.measurable_restrict n) (measurableSet_singleton w)).prod
      (measurableSet_eval_eq l y)
  have := measurableSet_preimage_of_fibres g hg
    {z | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (F.offset n (F.extendWord z.1)) +
      AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l
        ((F.q : QAdic F.q) ^ F.expSum n (F.extendWord z.1)) * z.2 = c}
  convert this using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, g]
  rw [F.eval_U]

theorem measurable_refreshU (hq : 0 < F.q) (n m : ℕ) :
    Measurable fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2 := by
  refine measurable_qadic fun l c => ?_
  have := countable_level (q := F.q) l
  let g : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) →
      (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)) × (Fin l → Fin F.q) :=
    fun ω => (AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (F.U n ω.1 ω.2.1),
      fun i => ω.2.2 i)
  have hg : ∀ c, MeasurableSet (g ⁻¹' {c}) := by
    rintro ⟨y, w⟩
    have : g ⁻¹' {(y, w)} = ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        (ω.1, ω.2.1)) ⁻¹' {x | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l
          (F.U n x.1 x.2) = y}) ∩
        ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => fun i : Fin l => ω.2.2 i) ⁻¹'
          {w}) := by
      ext ω; simp [g]
    rw [this]
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        ((F.measurable_U n) (measurableSet_eval_eq l y))
    · exact (Measurable.of_eval fun _ => (measurable_pi_apply _).comp
        (measurable_snd.comp measurable_snd)) (measurableSet_singleton w)
  let lift : (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)) → QAdic F.q :=
    fun y => (((Submodule.Quotient.mk_surjective _ y).choose : ℤ) : QAdic F.q)
  have hlift : ∀ y, AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (lift y) = y := fun y =>
    (eval_intCast _ l).trans (Submodule.Quotient.mk_surjective _ y).choose_spec
  let ext : (Fin l → Fin F.q) → ℕ → Fin F.q :=
    fun w i => if h : i < l then w ⟨i, h⟩ else ⟨0, hq⟩
  have := measurableSet_preimage_of_fibres g hg
    {z | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (refresh F.q m (lift z.1) (ext z.2)) = c}
  convert this using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, g]
  have key := eval_refresh_congr (m := m) (f := ω.2.2) (f' := ext fun i => ω.2.2 i)
    (hlift (AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ l (F.U n ω.1 ω.2.1))).symm
    (fun i hi => by simp only [ext, hi, ↓reduceDIte])
  exact ⟨fun h => key.symm.trans h, fun h => key.trans h⟩

/-- The classes modulo `q^M` of `B_n(w)`, over the words `w` of length `n` with `S_n(w) ≥ M`. -/
noncomputable def topClasses (n M : ℕ) :
    Finset (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ M • ⊤ : Submodule ℤ ℤ)) := by
  classical
  exact (Finset.univ.filter fun w : Fin n → Fin F.p => M ≤ F.expSum n (F.extendWord w)).image
    fun w => AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ M (F.offset n (F.extendWord w))

theorem card_topClasses_le (n M : ℕ) : (F.topClasses n M).card ≤ F.p ^ n := by
  classical
  unfold topClasses
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp

theorem mem_topClasses {n M : ℕ} {J : ℕ → Fin F.p} (hM : M ≤ F.expSum n J) (R : QAdic F.q) :
    AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ M (F.U n J R) ∈ F.topClasses n M := by
  classical
  have h := fun i hi => (F.extendWord_restrict (n := n) J i hi).symm
  unfold topClasses
  refine Finset.mem_image.mpr ⟨fun i => J i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rwa [← F.expSum_congr h n le_rfl]
  · change evalAdd F.q M _ = evalAdd F.q M (F.offset n J + _)
    rw [map_add, evalAdd_qpow_mul_eq_zero hM, add_zero, F.offset_congr h]

/-- The set `{u : u mod q^M ∈ topClasses}`. -/
def topSet (n M : ℕ) : Set (QAdic F.q) :=
  (fun u : QAdic F.q => AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ M u) ⁻¹'
    (F.topClasses n M : Set _)

theorem measurableSet_topSet (n M : ℕ) : MeasurableSet (F.topSet n M) := by
  have := countable_level (q := F.q) M
  exact measurableSet_preimage_of_fibres
    (fun u : QAdic F.q => AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ M u)
    (fun c => measurableSet_eval_eq M c) (F.topClasses n M : Set _)

theorem measurable_markedMap (k : ℕ) (δ : ℝ) (n m : ℕ) :
    Measurable fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      (F.marks k δ n m ω.1, F.U n ω.1 ω.2.1) := by
  have h1 : Measurable fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      F.marks k δ n m ω.1 := (F.measurable_marks k δ n m).comp measurable_fst
  have h2 : Measurable ((fun x : (ℕ → Fin F.p) × QAdic F.q => F.U n x.1 x.2) ∘
      (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => (ω.1, ω.2.1))) :=
    (F.measurable_U n).comp (measurable_fst.prodMk measurable_snd.fst)
  exact h1.prodMk h2

theorem measurable_refreshedMap (hq : 0 < F.q) (k : ℕ) (δ : ℝ) (n m : ℕ) :
    Measurable fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      (F.marks k δ n m ω.1, refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) := by
  refine Measurable.prodMk ((F.measurable_marks k δ n m).comp measurable_fst) ?_
  exact F.measurable_refreshU hq n m

/-- The lower bound under `Law(U_n)` in the proof of `drift_pos_of_uniform_erasure`. -/
theorem letters_le_markedLaw (hq : 0 < F.q) (k : ℕ) (δ : ℝ) (n m M : ℕ) :
    F.letters {J | M ≤ F.expSum n J} ≤
      F.markedLaw k δ n m (Set.univ ×ˢ F.topSet n M) := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  unfold markedLaw
  rw [Measure.map_apply (F.measurable_markedMap k δ n m)
    (MeasurableSet.univ.prod (F.measurableSet_topSet n M))]
  calc F.letters {J | M ≤ F.expSum n J}
      = F.erasureSpace ({J | M ≤ F.expSum n J} ×ˢ Set.univ) := by
        unfold erasureSpace; rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
        exact F.mem_topClasses hω.1 _

/-- The upper bound under `Law(E_m(U_n))` in the proof of `drift_pos_of_uniform_erasure`. -/
theorem refreshedLaw_le (hq : 0 < F.q) (k : ℕ) (δ : ℝ) (n m M : ℕ) :
    F.refreshedLaw k δ n m (Set.univ ×ˢ F.topSet n M) ≤
      (F.p : ℝ≥0∞) ^ n * ((F.q : ℝ≥0∞) ^ (M - m))⁻¹ := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  set b := (F.p : ℝ≥0∞) ^ n * ((F.q : ℝ≥0∞) ^ (M - m))⁻¹
  have hu : ∀ u : QAdic F.q, digitsLaw F.q {f | refresh F.q m u f ∈ F.topSet n M} ≤ b := by
    intro u
    have : {f | refresh F.q m u f ∈ F.topSet n M} = ⋃ c ∈ F.topClasses n M,
        {f | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ M (refresh F.q m u f) = c} := by
      ext f; simp [topSet]
    rw [this]
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => digitsLaw_refresh_eq_le hq u c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast F.card_topClasses_le n M) _
  have hs : MeasurableSet {ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) |
      refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2 ∈ F.topSet n M} :=
    (F.measurable_refreshU hq n m) (F.measurableSet_topSet n M)
  unfold refreshedLaw
  rw [Measure.map_apply (F.measurable_refreshedMap hq k δ n m)
    (MeasurableSet.univ.prod (F.measurableSet_topSet n M))]
  have he : (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      (F.marks k δ n m ω.1, refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2)) ⁻¹'
        (Set.univ ×ˢ F.topSet n M) =
      {ω | refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2 ∈ F.topSet n M} := by
    ext ω; simp
  rw [he]
  unfold erasureSpace
  rw [Measure.prod_apply hs]
  calc ∫⁻ J, ((haar F.q).prod (digitsLaw F.q)) (Prod.mk J ⁻¹' {ω :
        (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) |
          refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2 ∈ F.topSet n M}) ∂F.letters
      ≤ ∫⁻ _, b ∂F.letters := by
        refine lintegral_mono fun J => ?_
        rw [Measure.prod_apply (measurable_prodMk_left hs)]
        calc ∫⁻ R, digitsLaw F.q (Prod.mk R ⁻¹' (Prod.mk J ⁻¹' {ω :
              (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) |
                refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2 ∈ F.topSet n M})) ∂haar F.q
            ≤ ∫⁻ _, b ∂haar F.q := lintegral_mono fun R => hu (F.U n J R)
          _ = b := by rw [lintegral_const, measure_univ, mul_one]
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

/-- The weak law of large numbers for `S_n`, used in `drift_pos_of_uniform_erasure`. -/
theorem tendsto_letters_expSum_lt (κ : ℝ) (hκ : κ < F.mu) :
    Tendsto (fun n : ℕ => F.letters {J | (F.expSum n J : ℝ) < κ * n + 1}) atTop (𝓝 0) := by
  set ε := (F.mu - κ) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hm := tendstoInMeasure_of_tendsto_ae (μ := F.letters)
    (f := fun n J => (F.expSum n J : ℝ) / n) (g := fun _ => F.mu)
    (fun n => (((measurable_from_nat (f := fun x : ℕ => (x : ℝ))).comp
      (F.measurable_expSum n)).div_const _).aestronglyMeasurable) F.expSum_div_tendsto_ae
  have h := hm (ENNReal.ofReal ε) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop ⌈1 / ε⌉₊] with n hn
  refine measure_mono fun J hJ => ?_
  have hn' : 1 / ε < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
  have h1 : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hε] at hn'; linarith
  have h2 : (F.expSum n J : ℝ) / n < F.mu - ε := by
    rw [div_lt_iff₀ hn0]
    have hJ' : (F.expSum n J : ℝ) < κ * n + 1 := hJ
    have : 1 < ε * n := by rwa [div_lt_iff₀ hn0] at h1
    rw [hε_def] at this ⊢
    nlinarith
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- (iii) ⇒ (i): uniform erasure of digits forces `v > 0`. If `v < 0`, the first `n` letters
put `U_n` modulo `q^M` (`M = ⌈κ n⌉`, `log p / log q < κ < μ`) in at most `p^n` classes with
probability close to `1`, while erasing the digits from `m` on puts it there with probability at
most `p^n q^{m - M}`, which is small. -/
theorem drift_pos_of_uniform_erasure (F : Table) (hF : F.Admissible)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A)) : 0 < F.v := by
  rcases lt_or_gt_of_ne (F.drift_ne_zero hF) with hv | hv
  swap
  · exact hv
  exfalso
  obtain ⟨δ, -, hδ⟩ := h 1 le_rfl
  obtain ⟨C, hC, hCb⟩ := hδ 1 one_pos
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have hlq := F.log_q_pos hF
  have hq0 : (0 : ℝ) < F.q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hp0 := F.p_pos_real
  have hp1 : (1 : ℝ) ≤ F.p := by exact_mod_cast (by have := F.hp; omega : 1 ≤ F.p)
  set κ : ℝ := (Real.log F.p / Real.log F.q + F.mu) / 2 with hκ
  have hv' : Real.log F.p / Real.log F.q < F.mu := by
    rw [div_lt_iff₀ hlq]; unfold Table.v at hv; linarith
  have hκμ : κ < F.mu := by rw [hκ]; linarith
  have hκp : Real.log F.p < κ * Real.log F.q := by
    have : Real.log F.p / Real.log F.q < κ := by rw [hκ]; linarith
    rwa [div_lt_iff₀ hlq] at this
  have hκ0 : 0 < κ := by
    have := div_nonneg (Real.log_nonneg hp1) hlq.le
    have := F.mu_pos hF
    rw [hκ]; linarith
  set r : ℝ := (F.p : ℝ) * (F.q : ℝ) ^ (-κ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    rw [← Real.exp_log hp0, ← Real.exp_log (Real.rpow_pos_of_pos hq0 κ), Real.exp_lt_exp,
      Real.log_rpow hq0]
    exact hκp
  set m : ℕ := ⌈4 * C⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hCm : C * (m : ℝ) ^ (-1 : ℝ) < 1 / 4 := by
    have hm' : 4 * C < m := by
      rw [hm]; push_cast; linarith [Nat.le_ceil (4 * C)]
    have hm0 : (0 : ℝ) < m := by linarith
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hm0]
    linarith
  have hgeo : Tendsto (fun n : ℕ => (F.q : ℝ) ^ m * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((F.q : ℝ) ^ m)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n : ℕ, 1 ≤ n ∧ (m : ℝ) ≤ κ * n ∧
      (F.q : ℝ) ^ m * r ^ n < 1 / 4 ∧
      F.letters {J | (F.expSum n J : ℝ) < κ * n + 1} < ENNReal.ofReal (1 / 4) :=
    ((eventually_ge_atTop 1).and
      (((tendsto_natCast_atTop_atTop.const_mul_atTop hκ0).eventually_ge_atTop (m : ℝ)).and
      ((hgeo.eventually (gt_mem_nhds (by norm_num))).and
      ((F.tendsto_letters_expSum_lt κ hκμ).eventually
        (gt_mem_nhds (by norm_num)))))).exists
  set M : ℕ := ⌈κ * n⌉₊ with hM
  have hM1 : κ * n ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < κ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmM : m ≤ M := by exact_mod_cast hn2.trans hM1
  have := F.isProbabilityMeasure_erasureSpace hq
  have := (Measure.isProbabilityMeasure_map_iff
    (F.measurable_markedMap 1 δ n m).aemeasurable).mpr (F.isProbabilityMeasure_erasureSpace hq)
  have := (Measure.isProbabilityMeasure_map_iff
    (F.measurable_refreshedMap hq 1 δ n m).aemeasurable).mpr
      (F.isProbabilityMeasure_erasureSpace hq)
  have : IsProbabilityMeasure (F.markedLaw 1 δ n m) := by unfold markedLaw; assumption
  have : IsProbabilityMeasure (F.refreshedLaw 1 δ n m) := by unfold refreshedLaw; assumption
  have hE : MeasurableSet (Set.univ ×ˢ F.topSet n M : Set (Marks F.p 1 × QAdic F.q)) :=
    MeasurableSet.univ.prod (F.measurableSet_topSet n M)
  -- the two probabilities of the event `U mod q^M ∈ topClasses`
  have hS : F.letters.real {J | (F.expSum n J : ℝ) < κ * n + 1} < 1 / 4 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn4 |>.trans_le
      (by rw [ENNReal.toReal_ofReal (by norm_num)])
  have hmeas : MeasurableSet {J : ℕ → Fin F.p | M ≤ F.expSum n J} :=
    measurableSet_preimage_of_fibres _ (fun c => (F.measurable_expSum n)
      (measurableSet_singleton c)) _
  have hA : 3 / 4 < (F.markedLaw 1 δ n m).real (Set.univ ×ˢ F.topSet n M) := by
    have h1 : F.letters.real {J | M ≤ F.expSum n J} ≤
        (F.markedLaw 1 δ n m).real (Set.univ ×ˢ F.topSet n M) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (F.letters_le_markedLaw hq 1 δ n m M)
    have h2 : F.letters.real {J | M ≤ F.expSum n J}ᶜ ≤
        F.letters.real {J | (F.expSum n J : ℝ) < κ * n + 1} := by
      refine measureReal_mono fun J hJ => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hJ
      have : (F.expSum n J : ℝ) < M := by exact_mod_cast hJ
      show (F.expSum n J : ℝ) < κ * n + 1
      linarith
    rw [probReal_compl_eq_one_sub hmeas] at h2
    linarith
  have hB : (F.refreshedLaw 1 δ n m).real (Set.univ ×ˢ F.topSet n M) < 1 / 4 := by
    have h1 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (by simp) (by simp [hq.ne'])) (F.refreshedLaw_le hq 1 δ n m M)
    rw [← measureReal_def] at h1
    refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ hn3)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, pow_sub₀ _ hq0.ne' hmM, hr, mul_pow,
      ← Real.rpow_natCast ((F.q : ℝ) ^ (-κ)), ← Real.rpow_mul hq0.le]
    have hqM : (F.q : ℝ) ^ (-κ * n) ≥ ((F.q : ℝ) ^ M)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    rw [mul_inv, inv_inv]
    calc (F.p : ℝ) ^ n * (((F.q : ℝ) ^ M)⁻¹ * (F.q : ℝ) ^ m)
        = (F.q : ℝ) ^ m * ((F.p : ℝ) ^ n * ((F.q : ℝ) ^ M)⁻¹) := by ring
      _ ≤ (F.q : ℝ) ^ m * ((F.p : ℝ) ^ n * (F.q : ℝ) ^ (-κ * n)) := by gcongr
  have hTV := le_tvSup (F.markedLaw 1 δ n m) (F.refreshedLaw 1 δ n m) hE
  have hbound := hCb n m hn1 hm1
  unfold markedTV at hbound
  have := le_abs_self ((F.markedLaw 1 δ n m).real (Set.univ ×ˢ F.topSet n M) -
    (F.refreshedLaw 1 δ n m).real (Set.univ ×ˢ F.topSet n M))
  linarith

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
