/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import EquivalenceAbsoluteContinuityDigitErasureBrownian.WindowSpace

/-!
# Successive inspection windows and their exceptional probabilities
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace Table
variable (F : Table)

open scoped Classical

/-- The good indices strictly before the specified grid boundary. -/
noncomputable def gridCount (ε : ℝ) (h n : ℕ) (c : ℤ) (u : ℕ) (J : ℕ → Fin F.p) : ℕ :=
  ((range u).filter (F.GoodAt ε n c h J)).card

theorem gridCount_mono (ε : ℝ) (h n : ℕ) (c : ℤ) {u b : ℕ} (hu : u ≤ b)
    (J : ℕ → Fin F.p) : F.gridCount ε h n c u J ≤ F.gridCount ε h n c b J :=
  card_le_card (filter_subset_filter _ (range_mono hu))

theorem gridCount_congr (ε : ℝ) (h n : ℕ) (c : ℤ) (u : ℕ) (J J' : ℕ → Fin F.p)
    (he : ∀ x < h * u, J x = J' x) :
    F.gridCount ε h n c u J = F.gridCount ε h n c u J' := by
  unfold gridCount
  congr 1
  apply filter_congr
  intro i hi
  unfold GoodAt
  rw [F.expSum_congr he _ (Nat.mul_le_mul_left h (mem_range.mp hi).le)]

theorem gridCount_add (ε : ℝ) (h n : ℕ) (c : ℤ) {u b : ℕ} (hu : u ≤ b)
    (J : ℕ → Fin F.p) :
    F.gridCount ε h n c u J + ((Ico u b).filter (F.GoodAt ε n c h J)).card =
      F.gridCount ε h n c b J := by
  unfold gridCount
  rw [← card_union_of_disjoint, ← filter_union]
  · congr 2
    ext i
    simp only [mem_union, mem_range, mem_Ico]
    omega
  · simp only [disjoint_left, mem_filter, mem_range, mem_Ico]
    omega

set_option maxHeartbeats 800000 in
/-- Combine the first eligible trial with the two exceptional sums at the ends
of the search interval. The past threshold T is arbitrary. -/
theorem window_step (hF : F.Admissible) (hv : 0 < F.v) {ε : ℝ} {K : ℕ}
    (hε : 2 * ε * (F.p : ℝ) ^ K * (F.q : ℝ) ^ K < 1) (hε0 : 0 < ε)
    {h : ℕ} (hh : 0 < h) (hKh : h ≤ K) (hKd : h * F.dstar ≤ K) :
    let P := fun (x T : ℝ) (n : ℕ) (c : ℤ) =>
      F.letters.real {J | (F.gridCount ε h n c ⌊x * n⌋₊ J : ℝ) < T * Real.log n}
    ∃ a κ B : ℝ, 0 < a ∧ 0 < κ ∧ 0 ≤ B ∧
    ∀ x : ℝ, 0 < x → F.mu * (h * x) < 1 → ∃ y : ℝ, x < y ∧ F.mu * (h * y) < 1 ∧
      ∀ A : ℝ, 0 < A → ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n : ℕ in atTop, ∀ c : ℤ, ¬ (F.q : ℤ) ∣ c →
        ∀ T : ℝ, P y (T + κ) n c ≤ P x T n c + B * (n : ℝ) ^ (-a) * P x (T + κ) n c +
          W * (n : ℝ) ^ (-A) := by
  intro P
  obtain ⟨a, κ, B, ha, hκ, hB, htrial⟩ := F.deep_estimate hF hv hε hε0 hh hKh hKd
  refine ⟨a, κ, B, ha, hκ, hB, ?_⟩
  intro x hx hx'
  have hp : 0 < Real.log F.p := Real.log_pos (by exact_mod_cast F.hp)
  have hq := F.log_q_pos hF
  have hμ := F.mu_pos hF
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  let α := Real.log F.q / Real.log F.p
  have hα : 0 < α := div_pos hq hp
  have hv' : F.mu * α < 1 := by
    unfold α
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    unfold v at hv
    linarith
  obtain ⟨y, ρ, hρ, hy, hy', hgap⟩ := window_slack hμ hα hh' hv' hx'
  refine ⟨y, by linarith, hy', ?_⟩
  intro A hA
  let z := x + ρ
  have hz : 0 < z := add_pos hx hρ
  have hz' : F.mu * (h * z) < 1 :=
    lt_trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy hh') hμ) hy'
  let η := min (ρ / 2) (1 - F.mu * (h * z))
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  obtain ⟨C, hC⟩ := F.cut_deviation hF hA (mul_pos hh' hz) hη
  refine ⟨2 * max C 0, by positivity, ?_⟩
  filter_upwards [htrial, eventually_gt_atTop 0, log_large 1,
    window_space hρ hκ (3 * h + 2 * F.mu * h) (by positivity)] with n hn hn0 hl hs
  intro c hc T
  let t := Real.exp (1/4 * Real.log n)
  let u := ⌊x * n⌋₊
  let v₀ := ⌊z * n⌋₊
  let b := ⌊y * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have huv : u ≤ v₀ := Nat.floor_mono (mul_le_mul_of_nonneg_right (by unfold z; linarith) hn'.le)
  have hvb : v₀ ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_right hy.le hn'.le)
  have hub := huv.trans hvb
  have hu : (u : ℝ) ≤ x * n := Nat.floor_le (by positivity)
  have hv₀ : (v₀ : ℝ) ≤ z * n := Nat.floor_le (by positivity)
  have hu' : x * n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv₀' : (x + ρ) * n < (v₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : y * n < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hspace : 3 * h + 2 * F.mu * h + t ≤ ρ * n := hs.2
  let E := fun l : ℕ => {J | η * n ≤ |(F.expSum (h * l) J : ℝ) - F.mu * (h * l : ℕ)|}
  have hE : ∀ l ≤ v₀, F.letters.real (E l) ≤ max C 0 * (n : ℝ) ^ (-A) := by
    intro l hl'
    refine (hC n (h * l) hn0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hl').trans hv₀) hh'.le
  let G := {J | (((Ico u b).filter (F.GoodAt ε n c h J)).card : ℝ) < κ * Real.log n}
  let U := fun V : ℝ => {J | (F.gridCount ε h n c u J : ℝ) < V * Real.log n}
  let Q := fun (i : ℕ) (J : ℕ → Fin F.p) =>
    i < v₀ ∧ (F.mu * (h * x) - ρ) * n ≤ F.expSum (h * i) J ∧ F.expSum (h * i) J < n ∧
    F.badPair ε n c (F.expSum (h * i) J) (h * i + h) ∧
    t ^ 2 ≤ ((F.topH (F.triAt ε n c h J i) - (h * i + h) : ℕ) : ℝ)
  have hfirst : F.letters.real (U (T + κ) ∩ G ∩ {J | ∃ i ∈ Ico u b, Q i J}) ≤
      B * (n : ℝ) ^ (-a) * P x (T + κ) n c := by
    refine F.first_trial_le (h := h) (U (T + κ)) G Q ?_ ?_ ?_ (by positivity) ?_
    · intro J J' he
      simp only [U, Set.mem_ofPred_eq, F.gridCount_congr ε h n c u J J' he]
    · intro J J' he
      have heq : (Ico u b).filter (F.GoodAt ε n c h J) = (Ico u b).filter (F.GoodAt ε n c h J') := by
        apply filter_congr
        intro i hi
        unfold GoodAt
        rw [F.expSum_congr he _ (Nat.mul_le_mul_left h (mem_Ico.mp hi).2.le)]
      simp only [G, Set.mem_ofPred_eq, heq]
    · intro i _ J J' he
      unfold Q triAt
      rw [F.expSum_congr he _ le_rfl]
    · intro i hi w hw
      obtain ⟨hi', hlow, hlt, hbad, hdeep⟩ := hw
      refine hn c hc u i b (mem_Ico.mp hi).1 w hlt hbad hdeep ?_
      have hdep := F.depth_bound hF hε hc hlt (F.triAt_spec hbad)
      let D := F.topH (F.triAt ε n c h w i) - (h * i + h)
      have hdep' : (D : ℝ) ≤ α * ((1 - (F.mu * (h * x) - ρ)) * n) := by
        refine hdep.trans (mul_le_mul_of_nonneg_left ?_ hα.le)
        linarith
      have hiR : (i : ℝ) ≤ (x + ρ) * n := (Nat.cast_le.mpr hi'.le).trans hv₀
      change ((h * i : ℕ) : ℝ) + D + 2 * h + t ≤ ((h * b : ℕ) : ℝ)
      rw [Nat.cast_mul, Nat.cast_mul]
      nlinarith only [hdep', mul_le_mul_of_nonneg_left hiR hh'.le,
        mul_le_mul_of_nonneg_left hb.le hh'.le, hspace, mul_pos hμ hh',
        mul_le_mul_of_nonneg_right hgap hn'.le]
  have hsub : {J | (F.gridCount ε h n c b J : ℝ) < (T + κ) * Real.log n} ⊆
      (U T ∪ (U (T + κ) ∩ G ∩ {J | ∃ i ∈ Ico u b, Q i J})) ∪ (E u ∪ E v₀) := by
    intro J hJ
    change (F.gridCount ε h n c b J : ℝ) < (T + κ) * Real.log n at hJ
    by_cases hex : J ∈ E u ∪ E v₀
    · exact Or.inr hex
    left
    by_cases hsmall : J ∈ U T
    · exact Or.inl hsmall
    right
    have hsmall' : T * Real.log n ≤ (F.gridCount ε h n c u J : ℝ) := le_of_not_gt hsmall
    have hg : (((Ico u b).filter (F.GoodAt ε n c h J)).card : ℝ) < κ * Real.log n := by
      have hcount := congrArg (Nat.cast : ℕ → ℝ) (F.gridCount_add ε h n c hub J)
      rw [Nat.cast_add] at hcount
      linarith
    refine ⟨⟨lt_of_le_of_lt (Nat.cast_le.mpr (F.gridCount_mono ε h n c hub J)) hJ, hg⟩, ?_⟩
    have he₁ : |(F.expSum (h * u) J : ℝ) - F.mu * (h * u : ℕ)| < η * n :=
      lt_of_not_ge (fun h' => hex (Or.inl h'))
    have he₂ : |(F.expSum (h * v₀) J : ℝ) - F.mu * (h * v₀ : ℕ)| < η * n :=
      lt_of_not_ge (fun h' => hex (Or.inr h'))
    have hlt : F.expSum (h * v₀) J < n := by
      rw [Nat.cast_mul] at he₂
      have hlt' := mul_le_mul_of_nonneg_right (show η ≤ 1 - F.mu * (h * z) from min_le_right _ _) hn'.le
      have H := mul_le_mul_of_nonneg_left hv₀ (mul_pos hμ hh').le
      exact_mod_cast (show (F.expSum (h * v₀) J : ℝ) < n by linarith [(abs_lt.mp he₂).2])
    have hlen : (((Ico u v₀).filter (F.GoodAt ε n c h J)).card + 1) * (⌈t ^ 2⌉₊ + 2) < v₀ - u := by
      have hcc : ((Ico u v₀).filter (F.GoodAt ε n c h J)).card ≤ ((Ico u b).filter (F.GoodAt ε n c h J)).card := card_le_card (filter_subset_filter (F.GoodAt ε n c h J) (Ico_subset_Ico le_rfl hvb))
      have hcc' := lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr hcc) hg
      have H := mul_le_mul_of_nonneg_right (add_le_add_left hcc'.le 1)
        (show (0 : ℝ) ≤ (⌈t ^ 2⌉₊ : ℝ) + 2 by positivity)
      have hs' : (κ * Real.log n + 1) * ((⌈t ^ 2⌉₊ : ℝ) + 2) + 1 < ρ * n := hs.1
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub huv]
      push_cast
      linarith
    obtain ⟨i, hi, hi', hbad, hd⟩ := F.find_deep hF hε hc hh hKh hKd J hlt hlen
    obtain ⟨hui, hiv⟩ := mem_Ico.mp hi
    refine ⟨i, mem_Ico.mpr ⟨hui, hiv.trans_le hvb⟩, hiv, ?_, hi', hbad,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)⟩
    refine le_trans ?_ (Nat.cast_le.mpr (F.expSum_le_of_le (Nat.mul_le_mul_left h hui) J))
    rw [Nat.cast_mul] at he₁
    have hlt' := mul_le_mul_of_nonneg_right (show η ≤ ρ / 2 from min_le_left _ _) hn'.le
    have H := mul_le_mul_of_nonneg_left hu'.le (mul_pos hμ hh').le
    linarith only [hlt', H, (abs_lt.mp he₁).1, hspace, hh', show 0 < t from Real.exp_pos _]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hfirst))
    ((measureReal_union_le _ _).trans ((add_le_add (hE u huv) (hE v₀ le_rfl)).trans ?_))))
  exact le_of_eq (by ring)

end Table
end EquivalenceAbsoluteContinuityDigitErasureBrownian
