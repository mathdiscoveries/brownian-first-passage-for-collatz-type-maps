/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.UnitInterval

/-!
# Definitions: branch-power Collatz-type maps, q-adic offsets and first passages

This file holds the definitions that the statements in `Challenge.lean` use. The text of each
definition is identical to its copy in `Challenge.lean`. No definition contains a tactic proof.

* `Table`: the data `p`, `q`, `d_j`, `r_j` of a map, and `Table.Admissible`, the hypotheses
  of the setting.
* `Table.T`, `Table.tau`, `Table.hit`, `Table.wordCount`, `Table.Vk`: the map, first-passage
  time `τ_y`, entrance height `H_y` (valued in `Height`, which contains the cemetery `D`), the
  word counts `C_w` and the vector `V_k`.
* `shell X`: the uniform law of an integer in `[X, 2X)`.
* `QAdic q`: the inverse limit of the rings `ℤ/q^l ℤ`, with the inverse-limit topology and
  its Borel σ-algebra; `digit`, `fromDigits` and the Haar probability `haar q`.
* `Table.offset`, `Table.offsetLimit`, `Table.offsetLaw`: the series `B_n`, its limit `B_∞`
  and the law of `B_∞`; `Table.U` and `refresh` (the erasure `E_m`); `Table.marks` (the tuple
  `M_{n,k,m}`), and `Table.markedTV`.
* `Table.Gamma`, `Table.SigmaCov`: the covariance matrices `Γ_k` and `Σ_k`; `IsBrownianCov`: a
  Brownian motion on `[0, 1]` with a given covariance matrix.
* `Table.ClockCoupling`, `Table.IsEntranceLimit`, `Table.JointCoupling`, `Table.Deadline`,
  `Table.ConditionalPathLimit`: the properties (iv), (b), (a), (c) and (d) of the theorem.
-/

@[expose] public section

namespace EquivalenceAbsoluteContinuityDigitErasureBrownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## The map -/

/-- The data of a branch-power map: integers `p ≥ 2` and `q`, exponents `d j ≥ 0` and offsets
`r j` for the residues `j ∈ {0, …, p-1}` (`Fin p`). The hypotheses of the setting are in
`Table.Admissible`. -/
structure Table where
  /-- The modulus `p`. -/
  p : ℕ
  /-- The multiplier base `q`. -/
  q : ℕ
  /-- `p ≥ 2`. -/
  hp : 2 ≤ p
  /-- The exponent `d_j` of the branch of residue `j`. -/
  d : Fin p → ℕ
  /-- The offset `r_j` of the branch of residue `j`. -/
  r : Fin p → ℤ

/-- The ambient space `{0, 1, 2, …} ∪ {D}` of entrance heights: `height i` is the height `i` and
`cemetery` is the cemetery `D`. The value `height 0` is never `H_y(n)` for an admissible table and
`n ≥ 1`, because `T` keeps positive integers positive (`Table.T_spec`). For `y ≥ 1` it has mass
zero under the laws `ν_y` of `Table.IsEntranceLimit`, which `Table.entranceSupport y` carries. -/
inductive Height : Type where
  /-- The cemetery `D`. -/
  | cemetery : Height
  /-- The height `i`. -/
  | height : ℕ → Height

/-- The discrete σ-algebra on the entrance heights. -/
instance instMeasurableSpaceHeight : MeasurableSpace Height := ⊤

namespace Table

variable (F : Table)

/-- The hypotheses of the setting: `q ≥ 2`, `gcd(p, q) = 1`, the exponents `d_j` are not all
equal, `q^{d_j} j + r_j ≡ 0 (mod p)` for every residue `j`, and `q^{d_j} n + r_j > 0` for every
positive integer `n ≡ j (mod p)`. -/
structure Admissible : Prop where
  two_le_q : 2 ≤ F.q
  coprime : Nat.Coprime F.p F.q
  nonconst : ∃ i j, F.d i ≠ F.d j
  cong : ∀ j : Fin F.p, (F.q : ℤ) ^ F.d j * (j.val : ℤ) + F.r j ≡ 0 [ZMOD (F.p : ℤ)]
  pos : ∀ (n : ℕ) (j : Fin F.p), 0 < n → n % F.p = j.val → 0 < (F.q : ℤ) ^ F.d j * (n : ℤ) + F.r j

/-- The residue `n mod p`, as an element of `Fin p`. -/
def res (n : ℕ) : Fin F.p :=
  ⟨n % F.p, Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_two F.hp)⟩

/-- The map `T(n) = (q^{d_j} n + r_j) / p` for `n ≡ j (mod p)`. The integer quotient is
exact on positive integers of an admissible table, and its value is positive there. -/
def T (n : ℕ) : ℕ :=
  (((F.q : ℤ) ^ F.d (F.res n) * (n : ℤ) + F.r (F.res n)) / (F.p : ℤ)).toNat

/-- The mean exponent `μ = (1/p) Σ_j d_j`. -/
noncomputable def mu : ℝ := (∑ j, (F.d j : ℝ)) / F.p

/-- The drift `v = log p − μ log q` (natural logarithms). -/
noncomputable def v : ℝ := Real.log F.p - F.mu * Real.log F.q

/-- `σ = (log q) · sqrt((1/p) Σ_j (d_j − μ)²)`. -/
noncomputable def sigma : ℝ :=
  Real.log F.q * Real.sqrt ((∑ j, ((F.d j : ℝ) - F.mu) ^ 2) / F.p)

/-- The first-passage time `τ_y(x) = inf {a ≥ 0 : T^a(x) ≤ y}` in `ℕ∞`; the infimum of the
empty set is `⊤` (infinity). -/
noncomputable def tau (y : ℝ) (x : ℕ) : ℕ∞ :=
  ⨅ (a : ℕ) (_ : ((F.T^[a] x : ℕ) : ℝ) ≤ y), (a : ℕ∞)

/-- The entrance height `H_y(x) = T^{τ_y(x)}(x)` when `τ_y(x)` is finite, and the cemetery
`Height.cemetery` (the symbol `D`) otherwise. -/
noncomputable def hit (y : ℝ) (x : ℕ) : Height :=
  if F.tau y x = ⊤ then .cemetery else .height (F.T^[(F.tau y x).toNat] x)

/-- The count `C_w(x, y)` of indices `a` with `a + k ≤ s` (that is, `0 ≤ a ≤ s − k`) such that
`(T^{a+i}(x) mod p)_{i<k} = w`, where `s = τ_y(x)` (read through `ENat.toNat`; the statements
use it only where `τ_y(x)` is finite). Overlapping occurrences are counted. -/
noncomputable def wordCount (k : ℕ) (y : ℝ) (x : ℕ) (w : Fin k → Fin F.p) : ℕ :=
  ((Finset.range ((F.tau y x).toNat + 1)).filter
    (fun a => a + k ≤ (F.tau y x).toNat ∧ ∀ i : Fin k, F.res (F.T^[a + i] x) = w i)).card

/-- The vector `V_k(x, y) = (s − log(X/y)/v, (C_w − p^{-k} s)_w) ∈ ℝ^{1 + p^k}` with
`s = τ_y(x)`, for the source parameter `X`. The coordinate `none` is the clock coordinate and
the coordinate `some w` is the count of the word `w`. The norm of `EuclideanSpace` is the
Euclidean norm. -/
noncomputable def Vk (k : ℕ) (X : ℝ) (x : ℕ) (y : ℝ) :
    EuclideanSpace ℝ (Option (Fin k → Fin F.p)) :=
  WithLp.toLp 2 fun o => match o with
    | none => ((F.tau y x).toNat : ℝ) - Real.log (X / y) / F.v
    | some w => (F.wordCount k y x w : ℝ) - ((F.p : ℝ) ^ k)⁻¹ * ((F.tau y x).toNat : ℝ)

end Table

/-- The uniform law of an integer `N` in `[X, 2X)`. -/
noncomputable def shell (X : ℝ) : Measure ℕ :=
  uniformOn {n : ℕ | X ≤ n ∧ (n : ℝ) < 2 * X}

/-- The total variation distance between two measures: the supremum over measurable events `A`
of `|μ(A) − ν(A)|`. -/
noncomputable def tvSup {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |μ.real s.1 - ν.real s.1|

/-! ## Covariance and Brownian motion -/

namespace Table

variable (F : Table)

/-- The law of an i.i.d. sequence `(I_i)_{i ∈ ℤ}` of uniform letters in `{0, …, p-1}`. -/
noncomputable def lettersZ : Measure (ℤ → Fin F.p) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set (Fin F.p))

/-- The vector `Y_i = (d_{I_i} − μ, (1[(I_i, …, I_{i+k-1}) = w] − p^{-k})_w)`. -/
noncomputable def Yvec (k : ℕ) (i : ℤ) (I : ℤ → Fin F.p) : Option (Fin k → Fin F.p) → ℝ
  | none => (F.d (I i) : ℝ) - F.mu
  | some w => (if ∀ l : Fin k, I (i + ((l : ℕ) : ℤ)) = w l then 1 else 0) - ((F.p : ℝ) ^ k)⁻¹

/-- `Γ_k = Σ_{a = -k}^{k} E[Y_0 Y_a^T]`. -/
noncomputable def Gamma (k : ℕ) :
    Matrix (Option (Fin k → Fin F.p)) (Option (Fin k → Fin F.p)) ℝ :=
  fun o o' => ∑ a ∈ Finset.Icc (-(k : ℤ)) k, ∫ I, F.Yvec k 0 I o * F.Yvec k a I o' ∂F.lettersZ

/-- The diagonal of the linear map `D(x, f) = ((log q) x / v^{3/2}, f / sqrt v)`. -/
noncomputable def scaleD (k : ℕ) : Option (Fin k → Fin F.p) → ℝ
  | none => Real.log F.q / F.v ^ ((3 : ℝ) / 2)
  | some _ => 1 / Real.sqrt F.v

/-- `Σ_k = D Γ_k D^T`. -/
noncomputable def SigmaCov (k : ℕ) :
    Matrix (Option (Fin k → Fin F.p)) (Option (Fin k → Fin F.p)) ℝ :=
  Matrix.diagonal (F.scaleD k) * F.Gamma k * (Matrix.diagonal (F.scaleD k)).transpose

end Table

/-- `G` is a Brownian motion on `[0, 1]` with covariance matrix `S` under `P`: a centered
Gaussian process (all finite-dimensional laws Gaussian, every coordinate of every `G t`
of mean zero) with `G 0 = 0` almost surely, almost surely continuous paths, and
`E[G_i(s) G_j(t)] = min(s, t) S_{ij}`. The matrix `S` may be singular. -/
structure IsBrownianCov.{u, w} {Ω : Type u} {ι : Type w} [Fintype ι] [MeasurableSpace Ω]
    (G : unitInterval → Ω → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess G P
  zero : ∀ᵐ ω ∂P, G 0 ω = 0
  cont : ∀ᵐ ω ∂P, Continuous fun t => G t ω
  mean : ∀ t i, ∫ ω, G t ω i ∂P = 0
  cov : ∀ s t i j, ∫ ω, G s ω i * G t ω j ∂P = min (s : ℝ) (t : ℝ) * S i j

/-! ## q-adic integers -/

/-- `ℤ_q`, the inverse limit of the rings `ℤ / q^l ℤ` (the `q`-adic completion of `ℤ`), for any
`q`, prime or composite. -/
def QAdic (q : ℕ) : Type := AdicCompletion (Ideal.span {(q : ℤ)}) ℤ

/-- The ring structure of `ℤ_q`, that of the adic completion. -/
noncomputable instance instCommRingQAdic (q : ℕ) : CommRing (QAdic q) :=
  inferInstanceAs (CommRing (AdicCompletion (Ideal.span {(q : ℤ)}) ℤ))

/-- The inverse-limit topology on `ℤ_q`, induced from the product of the discrete rings
`ℤ / q^l ℤ`. -/
noncomputable instance instTopologicalSpaceQAdic (q : ℕ) : TopologicalSpace (QAdic q) :=
  TopologicalSpace.induced
    (fun x : QAdic q => fun n : ℕ => AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ n x)
    (@Pi.topologicalSpace ℕ _ fun _ => ⊥)

/-- The Borel σ-algebra of `ℤ_q`. -/
noncomputable instance instMeasurableSpaceQAdic (q : ℕ) : MeasurableSpace (QAdic q) :=
  borel (QAdic q)

/-- The base-`q` digit of index `i` of `x ∈ ℤ_q` (index `0` is the least significant digit):
`⌊(x mod q^{i+1}) / q^i⌋`, computed from any integer representative of `x mod q^{i+1}`. -/
noncomputable def digit (q : ℕ) (x : QAdic q) (i : ℕ) : ℕ :=
  ((Quotient.out (AdicCompletion.eval (Ideal.span {(q : ℤ)}) ℤ (i + 1) x) : ℤ) %
    ((q : ℤ) ^ (i + 1))).toNat / q ^ i

/-- The element `Σ_i a_i q^i` of `ℤ_q` with natural coefficients `a` (least significant first): the
limit of the partial sums. The `a_i` are its base-`q` digits when `q ≥ 2` and every `a_i < q`. -/
noncomputable def fromDigits (q : ℕ) (a : ℕ → ℕ) : QAdic q :=
  limUnder atTop fun n => ((∑ i ∈ Finset.range n, a i * q ^ i : ℕ) : QAdic q)

/-- The law of i.i.d. uniform base-`q` digits. -/
noncomputable def digitsLaw (q : ℕ) : Measure (ℕ → Fin q) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set (Fin q))

/-- The Haar probability of `ℤ_q`: the law of the element with independent uniform base-`q`
digits, least significant digit first. -/
noncomputable def haar (q : ℕ) : Measure (QAdic q) :=
  (digitsLaw q).map fun a => fromDigits q fun i => (a i : ℕ)

/-- The erasure `E_m(u)`: keep the first `m` base-`q` digits of `u` and replace every higher
digit by the corresponding digit of `f` (the fresh digits). -/
noncomputable def refresh (q m : ℕ) (u : QAdic q) (f : ℕ → Fin q) : QAdic q :=
  fromDigits q fun i => if i < m then digit q u i else (f i : ℕ)

/-- A value of the tuple `M_{n,k,m}` of marks. -/
structure Marks (p k : ℕ) where
  /-- The exponent sum `S_n`. -/
  expSum : ℕ
  /-- The number of occurrences of each word of length `k` in the forward string. -/
  counts : (Fin k → Fin p) → ℕ
  /-- The first `k` symbols of the forward string. -/
  firstK : List (Fin p)
  /-- The last `k` symbols of the forward string. -/
  lastK : List (Fin p)
  /-- The reversed prefix. -/
  pre : List (Fin p)

/-- The discrete σ-algebra on the marks. -/
instance instMeasurableSpaceMarks (p k : ℕ) : MeasurableSpace (Marks p k) := ⊤

/-- The number of indices `a` with `a + k ≤ length l` at which the word `w` occurs in the
list `l` (overlapping occurrences counted). -/
def listWordCount {p : ℕ} (k : ℕ) (l : List (Fin p)) (w : Fin k → Fin p) : ℕ :=
  ((Finset.range (l.length + 1)).filter
    (fun a => a + k ≤ l.length ∧ ∀ i : Fin k, l[a + (i : ℕ)]? = some (w i))).card

namespace Table

variable (F : Table)

/-- The law of the i.i.d. uniform letters `J_1, J_2, …` (`J_{i+1}` is the coordinate `i`). -/
noncomputable def letters : Measure (ℕ → Fin F.p) :=
  Measure.infinitePi fun _ => uniformOn (Set.univ : Set (Fin F.p))

/-- The exponent sum `S_n = Σ_{a=1}^{n} d_{J_a}`. -/
def expSum (n : ℕ) (J : ℕ → Fin F.p) : ℕ := ∑ i ∈ Finset.range n, F.d (J i)

/-- `B_n = Σ_{i=1}^{n} q^{S_{i-1}} p^{-i} r_{J_i}` in `ℤ_q`, where `p^{-1}` is the inverse of
the unit `p` (`Ring.inverse`). -/
noncomputable def offset (n : ℕ) (J : ℕ → Fin F.p) : QAdic F.q :=
  ∑ i ∈ Finset.range n,
    (F.q : QAdic F.q) ^ F.expSum i J * Ring.inverse (F.p : QAdic F.q) ^ (i + 1) *
      (F.r (J i) : QAdic F.q)

/-- `B_∞ = lim_{n → ∞} B_n` in `ℤ_q` (`limUnder`; the limit exists almost surely). -/
noncomputable def offsetLimit (J : ℕ → Fin F.p) : QAdic F.q :=
  limUnder atTop fun n => F.offset n J

/-- The law of `B_∞` on `ℤ_q`. -/
noncomputable def offsetLaw : Measure (QAdic F.q) := F.letters.map F.offsetLimit

/-- `U_n = B_n + q^{S_n} R`. -/
noncomputable def U (n : ℕ) (J : ℕ → Fin F.p) (R : QAdic F.q) : QAdic F.q :=
  F.offset n J + (F.q : QAdic F.q) ^ F.expSum n J * R

/-- The forward string `J_n J_{n-1} … J_1`. -/
def forwardString (n : ℕ) (J : ℕ → Fin F.p) : List (Fin F.p) :=
  (List.ofFn fun i : Fin n => J i).reverse

/-- The tuple `M_{n,k,m}`: `S_n`; the counts of all words of length `k` in the forward string;
its first `k` and last `k` symbols (the whole string if it is shorter); and the reversed
prefix `(J_1, …, J_{min(n, ⌊δ m⌋)})`. -/
noncomputable def marks (k : ℕ) (δ : ℝ) (n m : ℕ) (J : ℕ → Fin F.p) : Marks F.p k :=
  ⟨F.expSum n J, listWordCount k (F.forwardString n J), (F.forwardString n J).take k,
    (F.forwardString n J).drop (n - k), List.ofFn fun i : Fin (min n ⌊δ * m⌋₊) => J i⟩

/-- The joint law of `J`, a Haar `R` and fresh uniform digits, all independent. -/
noncomputable def erasureSpace : Measure ((ℕ → Fin F.p) × QAdic F.q × (ℕ → Fin F.q)) :=
  F.letters.prod ((haar F.q).prod (digitsLaw F.q))

/-- `Law(M_{n,k,m}, U_n)`. -/
noncomputable def markedLaw (k : ℕ) (δ : ℝ) (n m : ℕ) : Measure (Marks F.p k × QAdic F.q) :=
  F.erasureSpace.map fun ω => (F.marks k δ n m ω.1, F.U n ω.1 ω.2.1)

/-- `Law(M_{n,k,m}, E_m(U_n))`. -/
noncomputable def refreshedLaw (k : ℕ) (δ : ℝ) (n m : ℕ) : Measure (Marks F.p k × QAdic F.q) :=
  F.erasureSpace.map fun ω => (F.marks k δ n m ω.1, refresh F.q m (F.U n ω.1 ω.2.1) ω.2.2)

/-- `TV(Law(M_{n,k,m}, U_n), Law(M_{n,k,m}, E_m(U_n)))`. -/
noncomputable def markedTV (k : ℕ) (δ : ℝ) (n m : ℕ) : ℝ :=
  tvSup (F.markedLaw k δ n m) (F.refreshedLaw k δ n m)

/-! ## First passage: the properties (iv), (a)–(d) -/

/-- Property (iv) for given clock coefficients `a`, `b` and exponent `B`: there are `c, C > 0`
and `X₀ ≥ 3` such that for every real `X ≥ X₀` a uniform integer `N` in `[X, 2X)` and a
standard Brownian motion `W` can be coupled with
`P(τ_{L^B}(N) = ∞ or sup_{0 ≤ t ≤ 1} |τ_{h(t)}(N) − a t L − b sqrt(L) W(t)| > L^{1/2 − c})
≤ C L^{-c}`, where `L = log X` and `h(t) = max{L^B, X^{1-t}}`. -/
def ClockCoupling (a b B : ℝ) : Prop :=
  ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw N (shell X) P ∧ IsBrownianReal W P ∧
      P.real {ω | F.tau (Real.log X ^ B) (N ω) = ⊤ ∨
          ∃ t : ℝ≥0, t ≤ 1 ∧ Real.log X ^ ((1 : ℝ) / 2 - c) <
            |((F.tau (max (Real.log X ^ B) (X ^ (1 - (t : ℝ)))) (N ω)).toNat : ℝ) -
              a * t * Real.log X - b * Real.sqrt (Real.log X) * W t ω|}
        ≤ C * Real.log X ^ (-c)

/-- The set `{1, …, ⌊y⌋} ∪ {D}` of entrance heights. -/
def entranceSupport (y : ℝ) : Set Height :=
  {z | z = .cemetery ∨ ∃ i : ℕ, z = .height i ∧ 1 ≤ i ∧ (i : ℝ) ≤ y}

/-- Property (b) of a family `(ν_y)_{y ≥ 1}`: each `ν_y` is a probability measure carried by
`{1, …, ⌊y⌋} ∪ {D}`, and for every `ε ∈ (0, 1)` there are `c_ε, C_ε > 0` with
`TV(Law(H_y(N)), ν_y) ≤ C_ε (log X)^{-c_ε}` for every `X ≥ 3` and every `1 ≤ y ≤ X^{1-ε}`. -/
def IsEntranceLimit (ν : ℝ → Measure Height) : Prop :=
  (∀ y : ℝ, 1 ≤ y → IsProbabilityMeasure (ν y) ∧ ν y (entranceSupport y)ᶜ = 0) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
    ∀ y : ℝ, 1 ≤ y → y ≤ X ^ (1 - ε) →
      tvSup ((shell X).map (F.hit y)) (ν y) ≤ C * Real.log X ^ (-c)

/-- Projectivity: `(H_y)_* ν_z = ν_y` for all `1 ≤ y ≤ z`, with `H_y(D) = D`. -/
def Projective (ν : ℝ → Measure Height) : Prop :=
  ∀ y z : ℝ, 1 ≤ y → y ≤ z →
    (ν z).map (fun o => match o with
      | .cemetery => .cemetery
      | .height i => F.hit y i) = ν y

/-- Property (a) for a word length `k`, an exponent `B` and a family `ν`: there are `c, C > 0`
and `X₀ ≥ 3` such that for every `X ≥ X₀` one can couple a uniform `N` in `[X, 2X)`, a
Brownian motion `G` on `[0, 1]` of covariance `Σ_k` and `Z` with law `ν_{L^B}`, with `G`
independent of `Z`, so that `P(τ_{L^B}(N) = ∞ or H_{L^B}(N) ≠ Z or
sup_{0 ≤ t ≤ 1} ‖V_k(N, h(t)) − sqrt(L) G(t)‖ > L^{1/2 − c}) ≤ C L^{-c}`. -/
def JointCoupling (k : ℕ) (B : ℝ) (ν : ℝ → Measure Height) : Prop :=
  ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ)
      (G : unitInterval → Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p)))
      (Z : Ω → Height),
      IsProbabilityMeasure P ∧ HasLaw N (shell X) P ∧ IsBrownianCov G (F.SigmaCov k) P ∧
      HasLaw Z (ν (Real.log X ^ B)) P ∧ IndepFun Z (fun ω t => G t ω) P ∧
      P.real {ω | F.tau (Real.log X ^ B) (N ω) = ⊤ ∨ F.hit (Real.log X ^ B) (N ω) ≠ Z ω ∨
          ∃ t : unitInterval, Real.log X ^ ((1 : ℝ) / 2 - c) <
            ‖F.Vk k X (N ω) (max (Real.log X ^ B) (X ^ (1 - (t : ℝ)))) -
              Real.sqrt (Real.log X) • G t ω‖}
        ≤ C * Real.log X ^ (-c)

/-- Property (c) for a family `ν`: there are `A₀, C, d > 0` with
`P(τ_y(N) > A₀ log(2X)) ≤ C y^{-d}` for all `X ≥ 3` and `1 ≤ y ≤ X`, and
`ν_y({D}) ≤ C y^{-d}` for all `y ≥ 1`. -/
def Deadline (ν : ℝ → Measure Height) : Prop :=
  ∃ A₀ C d : ℝ, 0 < A₀ ∧ 0 < C ∧ 0 < d ∧
    (∀ X y : ℝ, 3 ≤ X → 1 ≤ y → y ≤ X →
      (shell X).real {n | F.tau y n = ⊤ ∨ A₀ * Real.log (2 * X) < ((F.tau y n).toNat : ℝ)}
        ≤ C * y ^ (-d)) ∧
    ∀ y : ℝ, 1 ≤ y → (ν y).real {Height.cemetery} ≤ C * y ^ (-d)

/-- Property (d) at a height `y`, an endpoint `i` and a word length `k`: conditionally on
`H_y(N) = i`, the process `t ↦ L^{-1/2} V_k(N, max{y, X^{1-t}})`, `0 ≤ t ≤ 1`, converges in
distribution as `X → ∞`, in the uniform metric on `[0, 1]`, to a Brownian motion `G` of
covariance `Σ_k`: for every such `G` and every bounded continuous `Φ` on the functions
`[0, 1] → ℝ^{1+p^k}` with the topology of uniform convergence, the conditional expectation of
`Φ` of the process tends to `E[Φ(G)]`. -/
def ConditionalPathLimit (y : ℝ) (i k : ℕ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (G : unitInterval → Ω → EuclideanSpace ℝ (Option (Fin k → Fin F.p))),
    IsProbabilityMeasure P → IsBrownianCov G (F.SigmaCov k) P →
    ∀ Φ : BoundedContinuousFunction
      (UniformFun unitInterval (EuclideanSpace ℝ (Option (Fin k → Fin F.p)))) ℝ,
      Tendsto (fun X : ℝ => ∫ n, Φ (UniformFun.ofFun fun t : unitInterval =>
          (Real.sqrt (Real.log X))⁻¹ • F.Vk k X n (max y (X ^ (1 - (t : ℝ)))))
            ∂(ProbabilityTheory.cond (shell X) (F.hit y ⁻¹' {Height.height i})))
        atTop (𝓝 (∫ ω, Φ (UniformFun.ofFun fun t => G t ω) ∂P))

end Table

end EquivalenceAbsoluteContinuityDigitErasureBrownian
