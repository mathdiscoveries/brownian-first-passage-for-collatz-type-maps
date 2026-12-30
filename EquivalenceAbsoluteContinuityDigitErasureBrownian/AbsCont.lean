/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EquivalenceAbsoluteContinuityDigitErasureBrownian.ErasureConverse
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform erasure gives absolute continuity ((iii) ⇒ (ii), Lemma 8(a))

* `haar_cylinder_eq`: for `q > 0`, every class modulo `q^L` has Haar mass exactly `q^{-L}`.
* `digitsLaw_refresh_mem_le`, `Table.erasureSpace_refresh_le`: for `q > 0`, the laws of
  `E_m(u)` and `E_m(U_n)` are at most `q^m` times Haar measure on unions of classes modulo
  `q^L`, `L ≥ m`.
* `Table.offsetLaw_absolutelyContinuous_of_tv`: for an admissible table `F`, if
  `TV(Law(U_n), Law(E_m(U_n))) ≤ ε_m` for all `n, m ≥ 1` with `ε_m → 0`, then the law of
  `B_∞` is absolutely continuous with respect to Haar measure.
* `Table.absolutelyContinuous_of_uniform_erasure`: for an admissible table `F`, property (iii)
  implies property (ii).

The written proof passes through the weak lower semicontinuity of total variation. Here an
open set `O` of small Haar measure is exhausted by the unions `O_L` of the classes modulo `q^L`
contained in it; on each `O_L` the law of `U_n` is compared with that of `E_m(U_n)` directly,
and `U_n ≡ B_∞ (mod q^L)` once `S_n ≥ L`.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section Cylinders

variable {q : ℕ}

/-- The base-`q` expansion of `N mod q^L`, used to find a digit sequence in a given class. -/
theorem sum_digits_eq_mod (N : ℕ) :
    ∀ L : ℕ, ∑ i ∈ Finset.range L, (N / q ^ i % q) * q ^ i = N % q ^ L
  | 0 => by simp [Nat.mod_one]
  | L + 1 => by
    rw [Finset.sum_range_succ, sum_digits_eq_mod N L, pow_succ, Nat.mod_mul]
    ring

/-- The levels of `ℤ_q` are finite, so unions of classes are finite unions. -/
theorem finite_level (hq : 0 < q) (l : ℕ) :
    Finite (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ)) := by
  refine Finite.of_surjective (fun i : Fin (q ^ l) =>
    (Submodule.Quotient.mk ((i : ℕ) : ℤ) :
      ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ l • ⊤ : Submodule ℤ ℤ))) ?_
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h0 : (0 : ℤ) < (q : ℤ) ^ l := by positivity
  have h1 := Int.emod_nonneg z h0.ne'
  have h2 := Int.emod_lt_of_pos z h0
  have e : ((q ^ l : ℕ) : ℤ) = (q : ℤ) ^ l := by push_cast; rfl
  refine ⟨⟨(z % (q : ℤ) ^ l).toNat, by omega⟩, ?_⟩
  change Submodule.Quotient.mk (((z % (q : ℤ) ^ l).toNat : ℕ) : ℤ) = _
  rw [mk_eq_mk_iff, Int.toNat_of_nonneg h1, Int.emod_def]
  exact ⟨-(z / (q : ℤ) ^ l), by ring⟩

/-- Every class modulo `q^L` has Haar mass exactly `q^{-L}`. -/
theorem haar_cylinder_eq (hq : 0 < q) (L : ℕ)
    (c : ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ)) :
    haar q {u | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u = c} =
      ((q : ℝ≥0∞) ^ L)⁻¹ := by
  refine le_antisymm (haar_cylinder_le hq L c) ?_
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have h0 : (0 : ℤ) < (q : ℤ) ^ L := by positivity
  have h1 := Int.emod_nonneg z h0.ne'
  have h2 := Int.emod_lt_of_pos z h0
  have e : ((q ^ L : ℕ) : ℤ) = (q : ℤ) ^ L := by push_cast; rfl
  set N : ℕ := (z % (q : ℤ) ^ L).toNat with hN
  have hNz : (N : ℤ) = z % (q : ℤ) ^ L := Int.toNat_of_nonneg h1
  have hNlt : N < q ^ L := by omega
  let a₀ : ℕ → Fin q := fun i => ⟨N / q ^ i % q, Nat.mod_lt _ hq⟩
  have hsub : Set.pi (Finset.range L : Set ℕ) (fun i => {a₀ i}) ⊆
      (fun a : ℕ → Fin q => fromDigits q fun i => (a i : ℕ)) ⁻¹'
        {u | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u = Submodule.Quotient.mk z} := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [eval_fromDigits, mk_eq_mk_iff]
    have hs : (∑ i ∈ Finset.range L, (a i : ℕ) * q ^ i) = N := by
      rw [← Nat.mod_eq_of_lt hNlt, ← sum_digits_eq_mod N L]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show a i = a₀ i from ha i (by simpa using hi)]
    rw [hs, hNz, Int.emod_def]
    exact ⟨-(z / (q : ℤ) ^ L), by ring⟩
  calc ((q : ℝ≥0∞) ^ L)⁻¹ = digitsLaw q (Set.pi (Finset.range L : Set ℕ) fun i => {a₀ i}) := by
        unfold digitsLaw
        rw [Measure.infinitePi_pi (μ := fun _ => uniformOn (Set.univ : Set (Fin q)))
          (s := Finset.range L) (t := fun i => {a₀ i}) (fun _ _ => MeasurableSet.of_discrete)]
        simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
        rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow, one_div]
    _ ≤ _ := measure_mono hsub
    _ = _ := by
        unfold haar
        rw [Measure.map_apply measurable_fromDigits_fin (measurableSet_eval_eq L _)]

/-- The union of the classes modulo `q^L` that lie in `G`. -/
def levelSet (q L : ℕ) (G : Set (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) :
    Set (QAdic q) :=
  (fun u : QAdic q => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u) ⁻¹' G

theorem measurableSet_levelSet (L : ℕ)
    (G : Set (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) :
    MeasurableSet (levelSet q L G) := by
  have := countable_level (q := q) L
  exact measurableSet_preimage_of_fibres
    (fun u : QAdic q => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u)
    (fun c => measurableSet_eval_eq L c) G

/-- The Haar mass of a union of classes, needed to compare it with the erased law. -/
theorem haar_levelSet (hq : 0 < q) (L : ℕ)
    (G : Set (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) (hG : G.Finite) :
    haar q (levelSet q L G) = hG.toFinset.card * ((q : ℝ≥0∞) ^ L)⁻¹ := by
  have hU : levelSet q L G = ⋃ c ∈ hG.toFinset,
      {u : QAdic q | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u = c} := by
    ext u; simp [levelSet]
  rw [hU, measure_biUnion_finset]
  · simp only [haar_cylinder_eq hq]
    rw [Finset.sum_const, nsmul_eq_mul]
  · intro c _ c' _ hcc'
    exact Set.disjoint_left.mpr fun _u hu hu' => hcc' (hu.symm.trans hu')
  · exact fun c _ => measurableSet_eval_eq L c

/-- The step of Lemma 8(a) that bounds the law of `E_m(u)` by `q^m` times Haar measure. -/
theorem digitsLaw_refresh_mem_le (hq : 0 < q) {m L : ℕ} (hmL : m ≤ L) (u : QAdic q)
    (G : Set (ℤ ⧸ ((Ideal.span {(q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) :
    digitsLaw q ((fun f => refresh q m u f) ⁻¹' levelSet q L G) ≤
      (q : ℝ≥0∞) ^ m * haar q (levelSet q L G) := by
  have := finite_level hq L
  have hG : G.Finite := Set.toFinite G
  have hU : (fun f => refresh q m u f) ⁻¹' levelSet q L G = ⋃ c ∈ hG.toFinset,
      {f | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L (refresh q m u f) = c} := by
    ext f; simp [levelSet]
  rw [hU, haar_levelSet hq L G hG]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => digitsLaw_refresh_eq_le (m := m) hq u c).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  have hpow : ((q : ℝ≥0∞) ^ (L - m))⁻¹ = (q : ℝ≥0∞) ^ m * ((q : ℝ≥0∞) ^ L)⁻¹ := by
    rw [show L = m + (L - m) by omega, pow_add, Nat.add_sub_cancel_left,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq0)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ hq0) (by simp), one_mul]
  rw [hpow]
  exact le_of_eq (by ring)

/-- The clopen part `O_L` of `O`: the classes modulo `q^L` contained in `O`. -/
def innerLevel (O : Set (QAdic q)) (L : ℕ) : Set (QAdic q) :=
  levelSet q L {c | {u : QAdic q | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u = c} ⊆ O}

theorem mem_innerLevel {O : Set (QAdic q)} {L : ℕ} {u : QAdic q} :
    u ∈ innerLevel O L ↔ {v : QAdic q | AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L v =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u} ⊆ O := Iff.rfl

theorem innerLevel_subset (O : Set (QAdic q)) (L : ℕ) : innerLevel O L ⊆ O :=
  fun _ hu => mem_innerLevel.mp hu rfl

theorem innerLevel_mono (O : Set (QAdic q)) : Monotone (innerLevel O) := by
  intro L L' hL u hu
  refine mem_innerLevel.mpr fun v hv => mem_innerLevel.mp hu ?_
  exact eval_eq_of_le hL hv

/-- An open set is exhausted by its clopen parts, since the classes form a basis. -/
theorem iUnion_innerLevel {O : Set (QAdic q)} (hO : IsOpen O) : ⋃ L, innerLevel O L = O := by
  refine Set.Subset.antisymm (Set.iUnion_subset (innerLevel_subset O)) fun u hu => ?_
  by_contra hne
  simp only [Set.mem_iUnion, not_exists] at hne
  have hex : ∀ L, ∃ v : QAdic q, AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L v =
      AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ L u ∧ v ∉ O := fun L => by
    obtain ⟨v, hv1, hv2⟩ := Set.not_subset.mp (fun h => hne L (mem_innerLevel.mpr h))
    exact ⟨v, hv1, hv2⟩
  choose v hv using hex
  have hlim : Tendsto v atTop (𝓝 u) := (tendsto_nhds_iff v u).mpr fun n => by
    filter_upwards [eventually_ge_atTop n] with L hL
    exact eval_eq_of_le hL (hv L).1
  obtain ⟨L, hL⟩ := (hlim.eventually (hO.mem_nhds hu)).exists
  exact (hv L).2 hL

end Cylinders

namespace Table

variable (F : Table)

theorem measurable_Umap (n : ℕ) :
    Measurable fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => F.U n ω.1 ω.2.1 := by
  have h2 : Measurable ((fun x : (ℕ → Fin F.p) × QAdic F.q => F.U n x.1 x.2) ∘
      (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => (ω.1, ω.2.1))) :=
    (F.measurable_U n).comp (measurable_fst.prodMk measurable_snd.fst)
  exact h2

/-- The bound on the erased law in Lemma 8(a), integrated over `J` and `R`. -/
theorem erasureSpace_refresh_le (hq : 0 < F.q) {m L : ℕ} (hmL : m ≤ L) (n : ℕ)
    (G : Set (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) :
    F.erasureSpace ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ⁻¹' levelSet F.q L G) ≤
      (F.q : ℝ≥0∞) ^ m * haar F.q (levelSet F.q L G) := by
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  set b := (F.q : ℝ≥0∞) ^ m * haar F.q (levelSet F.q L G)
  have hs := (F.measurable_refreshU hq n m) (measurableSet_levelSet L G)
  unfold erasureSpace
  rw [Measure.prod_apply hs]
  calc ∫⁻ J, ((haar F.q).prod (digitsLaw F.q)) (Prod.mk J ⁻¹'
        ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
          refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ⁻¹' levelSet F.q L G)) ∂F.letters
      ≤ ∫⁻ _, b ∂F.letters := by
        refine lintegral_mono fun J => ?_
        rw [Measure.prod_apply (measurable_prodMk_left hs)]
        calc ∫⁻ R, digitsLaw F.q (Prod.mk R ⁻¹' (Prod.mk J ⁻¹'
              ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
                refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ⁻¹' levelSet F.q L G))) ∂haar F.q
            ≤ ∫⁻ _, b ∂haar F.q :=
              lintegral_mono fun R => digitsLaw_refresh_mem_le hq hmL (F.U n J R) G
          _ = b := by rw [lintegral_const, measure_univ, mul_one]
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

/-- The step of Lemma 8(a) where `U_n` is compared with `B_∞` on a union of classes modulo
`q^L`: outside `{S_n < L}` they lie in the same class. -/
theorem offsetLaw_levelSet_le (hF : F.Admissible) (n L : ℕ)
    (G : Set (ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ))) :
    F.offsetLaw (levelSet F.q L G) ≤
      (F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1) (levelSet F.q L G) +
        F.letters {J | F.expSum n J < L} := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have := isProbabilityMeasure_haar hq
  have := isProbabilityMeasure_digitsLaw hq
  have hA := measurableSet_levelSet (q := F.q) L G
  unfold offsetLaw
  rw [Measure.map_apply_of_aemeasurable (F.aemeasurable_offsetLimit hF) hA,
    Measure.map_apply (F.measurable_Umap n) hA]
  set good := {J : ℕ → Fin F.p | Tendsto (fun n => F.offset n J) atTop
    (𝓝 (F.offsetLimit J))}
  have hgood : F.letters goodᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (by
      filter_upwards [F.offset_tendsto_ae hF] with J hJ
      simpa [good] using hJ)
  set Y := {J : ℕ → Fin F.p | F.offsetLimit J ∈ levelSet F.q L G ∧ L ≤ F.expSum n J ∧ J ∈ good}
  have hY : F.letters Y ≤ F.erasureSpace
      ((fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => F.U n ω.1 ω.2.1) ⁻¹'
        levelSet F.q L G) := by
    calc F.letters Y = F.erasureSpace (Y ×ˢ Set.univ) := by
          unfold erasureSpace; rw [Measure.prod_prod, measure_univ, mul_one]
      _ ≤ _ := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨h1, h2, h3⟩ := hω.1
          have e1 : AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L (F.U n ω.1 ω.2.1) =
              AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L (F.offset n ω.1) := by
            change evalAdd F.q L (F.offset n ω.1 + _) = evalAdd F.q L (F.offset n ω.1)
            rw [map_add, evalAdd_qpow_mul_eq_zero h2, add_zero]
          have e2 := eval_eq_of_le h2 (F.eval_offsetLimit h3 n)
          show AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L (F.U n ω.1 ω.2.1) ∈ G
          rw [e1, ← e2]
          exact h1
  have hsub : F.offsetLimit ⁻¹' levelSet F.q L G ⊆ (Y ∪ {J | F.expSum n J < L}) ∪ goodᶜ := by
    intro J hJ
    by_cases hg : J ∈ good
    · by_cases hL : L ≤ F.expSum n J
      · exact Or.inl (Or.inl ⟨hJ, hL, hg⟩)
      · exact Or.inl (Or.inr (by simpa using hL))
    · exact Or.inr hg
  calc F.letters (F.offsetLimit ⁻¹' levelSet F.q L G)
      ≤ F.letters Y + F.letters {J | F.expSum n J < L} + F.letters goodᶜ :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
    _ ≤ _ := by rw [hgood, add_zero]; exact add_le_add_left hY _

/-- `P(S_n < L) → 0`, used to pass from `U_n` to `B_∞` in Lemma 8(a). -/
theorem tendsto_letters_expSum_lt_const (hF : F.Admissible) (L : ℕ) :
    Tendsto (fun n => F.letters.real {J | F.expSum n J < L}) atTop (𝓝 0) := by
  have hm : ∀ n, NullMeasurableSet {J : ℕ → Fin F.p | F.expSum n J < L} F.letters :=
    fun n => ((F.measurable_expSum n)
      (MeasurableSet.of_discrete (s := {k : ℕ | k < L}))).nullMeasurableSet
  have hanti : Antitone fun n => {J : ℕ → Fin F.p | F.expSum n J < L} :=
    fun a b hab J hJ => lt_of_le_of_lt (F.expSum_mono J hab) hJ
  have hlim := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top _ _⟩
  have h0 : F.letters (⋂ n, {J : ℕ → Fin F.p | F.expSum n J < L}) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (by
      filter_upwards [F.expSum_tendsto_ae hF] with J hJ
      obtain ⟨n, hn⟩ := (hJ.eventually_ge_atTop L).exists
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt]
      exact ⟨n, hn⟩)
  rw [h0] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- Lemma 8(a). If, for some `ε` with `ε_m → 0`,
`TV(Law(U_n), Law(E_m(U_n))) ≤ ε_m` for all `n, m ≥ 1`, then the law of `B_∞` is absolutely
continuous with respect to Haar measure on `ℤ_q`. -/
theorem offsetLaw_absolutelyContinuous_of_tv (F : Table) (hF : F.Admissible) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      tvSup (F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1)
        (F.erasureSpace.map fun ω => refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ≤ ε m) :
    F.offsetLaw ≪ haar F.q := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  have := isProbabilityMeasure_haar hq
  have := F.isProbabilityMeasure_offsetLaw hF
  have := F.isProbabilityMeasure_erasureSpace hq
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 => ?_
  have key : ∀ m : ℕ, 1 ≤ m → ∀ η : ℝ, 0 < η →
      F.offsetLaw.real s ≤ (F.q : ℝ) ^ m * η + ε m := by
    intro m hm η hη
    obtain ⟨O, hsO, hO, hOη⟩ := Set.exists_isOpen_lt_of_lt (μ := haar F.q) s
      (ENNReal.ofReal η) (by rw [hs0]; exact ENNReal.ofReal_pos.mpr hη)
    have hbound : ∀ L, m ≤ L →
        F.offsetLaw.real (innerLevel O L) ≤ (F.q : ℝ) ^ m * η + ε m := by
      intro L hmL
      set G := {c : ℤ ⧸ ((Ideal.span {(F.q : ℤ)}) ^ L • ⊤ : Submodule ℤ ℤ) |
        {u : QAdic F.q | AdicCompletion.eval (Ideal.span {(F.q : ℤ)}) ℤ L u = c} ⊆ O}
      have hA : innerLevel O L = levelSet F.q L G := rfl
      have hAm := measurableSet_levelSet (q := F.q) L G
      have hn : ∀ n : ℕ, 1 ≤ n → F.offsetLaw.real (innerLevel O L) ≤
          (F.q : ℝ) ^ m * η + ε m + F.letters.real {J | F.expSum n J < L} := by
        intro n hn
        have h1 : IsProbabilityMeasure (F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1) :=
          (Measure.isProbabilityMeasure_map_iff (F.measurable_Umap n).aemeasurable).mpr
            inferInstance
        have h2 : IsProbabilityMeasure (F.erasureSpace.map fun ω =>
            refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) :=
          (Measure.isProbabilityMeasure_map_iff
            (F.measurable_refreshU hq n m).aemeasurable).mpr inferInstance
        have hE := F.offsetLaw_levelSet_le hF n L G
        have hE' : F.offsetLaw.real (levelSet F.q L G) ≤
            (F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1).real (levelSet F.q L G) +
              F.letters.real {J | F.expSum n J < L} :=
          (ENNReal.toReal_mono (by finiteness) hE).trans_eq
            (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
        have hTV := (le_tvSup _ _ hAm).trans (h n m hn hm)
        have hR : (F.erasureSpace.map fun ω =>
            refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2).real (levelSet F.q L G) ≤
              (F.q : ℝ) ^ m * η := by
          rw [measureReal_def, Measure.map_apply (F.measurable_refreshU hq n m) hAm]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          refine (F.erasureSpace_refresh_le hq hmL n G).trans ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_natCast]
          gcongr
          exact ((measure_mono (innerLevel_subset O L)).trans hOη.le)
        rw [hA]
        have := le_abs_self ((F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1).real
          (levelSet F.q L G) - (F.erasureSpace.map fun ω =>
            refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2).real (levelSet F.q L G))
        linarith
      have hlim := (F.tendsto_letters_expSum_lt_const hF L).const_add
        ((F.q : ℝ) ^ m * η + ε m)
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hn)
    have hb0 : 0 ≤ (F.q : ℝ) ^ m * η + ε m := measureReal_nonneg.trans (hbound m le_rfl)
    have hO' : F.offsetLaw O ≤ ENNReal.ofReal ((F.q : ℝ) ^ m * η + ε m) := by
      rw [← iUnion_innerLevel hO, (innerLevel_mono O).measure_iUnion]
      refine iSup_le fun L => ?_
      refine (measure_mono (innerLevel_mono O (Nat.le_add_left L m))).trans ?_
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hbound _ (Nat.le_add_right m L))
    exact (measureReal_mono hsO).trans (ENNReal.toReal_le_of_le_ofReal hb0 hO')
  have hq0 : (0 : ℝ) < F.q := by exact_mod_cast hq
  have h1 : ∀ m : ℕ, 1 ≤ m → F.offsetLaw.real s ≤ ε m := by
    intro m hm
    refine le_of_forall_pos_le_add fun e he => ?_
    have := key m hm (e / (F.q : ℝ) ^ m) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity), add_comm] at this
  have h2 : F.offsetLaw.real s ≤ 0 := ge_of_tendsto hε ((eventually_ge_atTop 1).mono h1)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm h2 measureReal_nonneg)

/-- Forgetting the marks does not increase total variation; this is how property (iii),
stated with marks, is used in Lemma 8(a). -/
theorem tvSup_snd_le_markedTV (hq : 0 < F.q) (k : ℕ) (δ : ℝ) (n m : ℕ) :
    tvSup (F.erasureSpace.map fun ω => F.U n ω.1 ω.2.1)
        (F.erasureSpace.map fun ω => refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ≤
      F.markedTV k δ n m := by
  have := F.isProbabilityMeasure_erasureSpace hq
  have : IsProbabilityMeasure (F.markedLaw k δ n m) :=
    (Measure.isProbabilityMeasure_map_iff (F.measurable_markedMap k δ n m).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure (F.refreshedLaw k δ n m) :=
    (Measure.isProbabilityMeasure_map_iff
      (F.measurable_refreshedMap hq k δ n m).aemeasurable).mpr inferInstance
  have : Nonempty {s : Set (QAdic F.q) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  have hE : MeasurableSet (Set.univ ×ˢ s.1 : Set (Marks F.p k × QAdic F.q)) :=
    MeasurableSet.univ.prod s.2
  have hT := le_tvSup (F.markedLaw k δ n m) (F.refreshedLaw k δ n m) hE
  unfold markedTV
  refine le_trans (le_of_eq ?_) hT
  have e1 : (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      (F.marks k δ n m ω.1, F.U n ω.1 ω.2.1)) ⁻¹' (Set.univ ×ˢ s.1) =
      (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) => F.U n ω.1 ω.2.1) ⁻¹' s.1 := by
    ext ω; simp
  have e2 : (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
      (F.marks k δ n m ω.1, refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2)) ⁻¹' (Set.univ ×ˢ s.1) =
      (fun ω : (ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q) =>
        refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2) ⁻¹' s.1 := by
    ext ω; simp
  unfold markedLaw refreshedLaw
  rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    Measure.map_apply (F.measurable_Umap n) s.2,
    Measure.map_apply (F.measurable_refreshU hq n m) s.2,
    Measure.map_apply (F.measurable_markedMap k δ n m) hE,
    Measure.map_apply (F.measurable_refreshedMap hq k δ n m) hE, e1, e2]

/-- (iii) ⇒ (ii): if for every `k ≥ 1` there is `δ > 0` such that for every `A > 0` some
`C > 0` has `markedTV k δ n m ≤ C m^{-A}` for all `n, m ≥ 1`, then the law of `B_∞` is
absolutely continuous with respect to Haar measure. Only `k = 1` and `A = 1` are used. -/
theorem absolutelyContinuous_of_uniform_erasure (F : Table) (hF : F.Admissible)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → F.markedTV k δ n m ≤ C * (m : ℝ) ^ (-A)) :
    F.offsetLaw ≪ haar F.q := by
  have hq : 0 < F.q := by have := hF.two_le_q; omega
  obtain ⟨δ, -, hδ⟩ := h 1 le_rfl
  obtain ⟨C, -, hC⟩ := hδ 1 one_pos
  refine F.offsetLaw_absolutelyContinuous_of_tv hF (fun m => C * (m : ℝ) ^ (-1 : ℝ)) ?_
    fun n m hn hm => (F.tvSup_snd_le_markedTV hq 1 δ n m).trans (hC n m hn hm)
  have h0 := ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h0
  exact h0

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
