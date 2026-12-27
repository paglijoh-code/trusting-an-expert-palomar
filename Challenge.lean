/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Trusting an expert about a question

You are uncertain about the world and about what an expert thinks of it. *Total Trust* says that,
conditional on the expert's estimate of a quantity being at least `t`, your own estimate of it is at least
`t`. *Value* says that you expect following the expert's recommendation, in every decision problem, to be
at least as good as any one of the options. Dorst, Levinstein, Salow, Husic and Fitelson (2021) proved the
two equivalent, and conjectured that they stay equivalent when both are restricted to what turns on a
given question. This file states that the conjecture fails for questions with three answers
(`theorem_counter`), that passing every problem with a bounded number of options does not repair it
(`theorem_next`, `theorem_half`), how much can then be lost (`theorem_upper`), what does suffice
(`theorem_joint`, `theorem_flow`), and where the conjecture is right (`theorem_line`). The proofs are in
`Solution.lean`.

Everything is finite. A question is given by the map `q` from worlds to answers, and its cells are the
sets of worlds with the same answer. The numbers of the theorems, and the short names in brackets, are those
of the version of the paper that is in preparation as a preprint. The last part has results that are only in
the earlier version, draft 6. `theorem_flow` is a theorem of Morris and Shin (1997), and `theorem_global` is
the theorem of Dorst et al.
-/

namespace TrustingExpert

open Finset Filter Topology
open Real (exp)

/-! ## Credences, trust and value -/

section

variable {Ω κ : Type*} [Fintype Ω]

/-- A credence function on the finite set `Ω`: nonnegative weights with sum one. -/
structure Credence (Ω : Type*) [Fintype Ω] where
  /-- The weight of each world. -/
  w : Ω → ℝ
  /-- Weights are nonnegative. -/
  nonneg : ∀ ω, 0 ≤ w ω
  /-- Weights sum to one. -/
  sum_one : ∑ ω, w ω = 1

/-- The credence of the proposition `A`. -/
def Credence.pr (c : Credence Ω) (A : Finset Ω) : ℝ := ∑ ω ∈ A, c.w ω

/-- An expert, as a frame: the expert's credence function at each world. -/
abbrev Frame (Ω : Type*) [Fintype Ω] := Ω → Credence Ω

/-- The expectation `E_c(X) = ∑ c(ω) X(ω)` of the quantity `X` under the credence `c`. -/
def expect (c : Credence Ω) (X : Ω → ℝ) : ℝ := ∑ ω, c.w ω * X ω

/-- The conditional expectation `E_c(X | A)`. It is used only when `c(A) > 0`. -/
noncomputable def condExpect (c : Credence Ω) (X : Ω → ℝ) (A : Finset Ω) : ℝ :=
  (∑ ω ∈ A, c.w ω * X ω) / c.pr A

open Classical in
/-- The proposition `[E(X) ≥ t]`: the worlds at which the expert expects `X` to be at least `t`. -/
noncomputable def expectAtLeast (P : Frame Ω) (X : Ω → ℝ) (t : ℝ) : Finset Ω :=
  univ.filter fun w => t ≤ expect (P w) X

/-- **Total Trust**: for every quantity `X` and every `t`, `E_π(X | [E(X) ≥ t]) ≥ t`. -/
def TotalTrust (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ (X : Ω → ℝ) (t : ℝ), 0 < π.pr (expectAtLeast P X t) →
    t ≤ condExpect π X (expectAtLeast P X t)

/-- A decision problem with `n` options is a family `O : Fin n → Ω → ℝ` of payoffs. The strategy `S`
is recommended if at every world it picks an option that is best by the expert's credence there. -/
def Recommended (P : Frame Ω) {n : ℕ} (O : Fin n → Ω → ℝ) (S : Ω → Fin n) : Prop :=
  ∀ w j, expect (P w) (O j) ≤ expect (P w) (O (S w))

/-- The strategy `S` picks, at every world, the only option that is best for the expert there. -/
def StrictlyRecommended (P : Frame Ω) {n : ℕ} (O : Fin n → Ω → ℝ) (S : Ω → Fin n) : Prop :=
  ∀ w j, j ≠ S w → expect (P w) (O j) < expect (P w) (O (S w))

/-- The payoff of following `S`: at the world `w`, what the option `S w` pays there. -/
def follow {n : ℕ} (O : Fin n → Ω → ℝ) (S : Ω → Fin n) : Ω → ℝ := fun w => O (S w) w

/-- The strategy picks the same option at worlds where the expert has the same credence function. -/
def RespectsBeliefs (P : Frame Ω) {n : ℕ} (S : Ω → Fin n) : Prop :=
  ∀ x y, P x = P y → S x = S y

/-- **Value**: in every finite decision problem, following a recommended strategy that respects the
expert's beliefs is expected by `π` to do at least as well as any option. -/
def Value (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n), RespectsBeliefs P S → Recommended P O S →
    ∀ j, expect π (O j) ≤ expect π (follow O S)

/-- The quantity `X` is about the question `q`: it is constant on each cell. -/
def QMeasurable (q : Ω → κ) (X : Ω → ℝ) : Prop := ∀ v w, q v = q w → X v = X w

/-- **Total Trust about the question** `q`: Total Trust for the quantities about `q`. -/
def TotalTrustQ (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ X : Ω → ℝ, QMeasurable q X → ∀ t : ℝ, 0 < π.pr (expectAtLeast P X t) →
    t ≤ condExpect π X (expectAtLeast P X t)

/-- **Value about the question** `q`: Value for the problems whose options are all about `q`. -/
def ValueQ (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
    RespectsBeliefs P S → Recommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)

open Classical in
/-- The credence of the cell of `q` that contains `u`. The function `cellCred q c` is the marginal of
`c` on the question. -/
noncomputable def cellCred (q : Ω → κ) (c : Credence Ω) (u : Ω) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => q ω = q u), c.w ω

/-- The strategy depends only on the expert's marginal: it picks the same option at worlds where the
expert gives every cell the same credence. -/
def DependsOnMarginal (q : Ω → κ) (P : Frame Ω) {n : ℕ} (S : Ω → Fin n) : Prop :=
  ∀ v w, (∀ u, cellCred q (P v) u = cellCred q (P w) u) → S v = S w

/-- **Marginal Value about the question**: Value about `q` for strategies that depend only on the
expert's marginal. -/
def ValueQMarginal (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
    DependsOnMarginal q P S → Recommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)

/-- **Strict Value about the question**: Value about `q` for the problems in which the expert has
only one best option at every world. -/
def ValueQStrict (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
    StrictlyRecommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)

/-- Marginal Value about `q` for the problems with at most `k` options, all options counted. -/
def ValueQK (k : ℕ) (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ n : ℕ, n ≤ k → ∀ (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
    DependsOnMarginal q P S → Recommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)

/-- The same with a larger class of strategies: Value about `q` for the problems with at most `k` options,
for strategies that respect the expert's beliefs. -/
def ValueQKBeliefs (k : ℕ) (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ n : ℕ, n ≤ k → ∀ (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
    RespectsBeliefs P S → Recommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)

/-- The question `Q⁺`: the answer to `q` together with the expert's marginal on `q`. -/
noncomputable def qPlus (q : Ω → κ) (P : Frame Ω) : Ω → κ × (Ω → ℝ) :=
  fun w => (q w, cellCred q (P w))

/-- The value `o · x = ∑ o(u) x(u)` of an option `o` at a point `x`, both given by coordinates. -/
def payoff [Fintype κ] (o x : κ → ℝ) : ℝ := ∑ u, o u * x u

end

/-! ## The opinion about the question -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

open Classical in
/-- The marginal of the credence `c` on the question `q`: the credence of each answer. -/
noncomputable def marg (q : Ω → κ) (c : Credence Ω) (t : κ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => q ω = t), c.w ω

open Classical in
/-- The expert's opinions about the question at the worlds of positive weight. -/
noncomputable def opinions (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Finset (κ → ℝ) :=
  (univ.filter fun w => 0 < π.w w).image fun w => marg q (P w)

open Classical in
/-- The weight of the worlds where the expert's opinion is `x` and the answer is `t`. -/
noncomputable def joint (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) (t : κ) : ℝ :=
  ∑ w ∈ univ.filter (fun w => marg q (P w) = x ∧ q w = t), π.w w

end

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- `π` is calibrated to the expert about the question: given that the expert's opinion is `x`, its own
is `x`. -/
def Calibrated (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ x ∈ opinions q π P, ∀ t, joint q π P x t / ∑ s, joint q π P x s = x t

end

section

variable {Ω : Type*} [Fintype Ω]

/-- The expert is certain of their own credences. -/
def Introspective (P : Frame Ω) : Prop := ∀ v w, 0 < (P w).w v → P v = P w

end

/-! ## The condition of Morris and Shin -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- The weight `μ_x` of the worlds where the expert's opinion is `x`. -/
noncomputable def mass (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) : ℝ :=
  ∑ t, joint q π P x t

/-- The opinion `c_x` of `π` about the question, given that the expert's opinion is `x`. -/
noncomputable def truth (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) (t : κ) : ℝ :=
  joint q π P x t / mass q π P x

/-- The process of Morris and Shin. It starts at the opinion `x` with probability `ν x`, moves from `x`
to `y` in proportion to `lam x y`, and stops at `x` in proportion to the weight of `x`. The equation says
that each opinion is the average of what comes next, whether another opinion or the truth. -/
def IsFlow (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (ν : (κ → ℝ) → ℝ)
    (lam : (κ → ℝ) → (κ → ℝ) → ℝ) : Prop :=
  (∀ x ∈ opinions q π P, 0 ≤ ν x) ∧
  (∀ x ∈ opinions q π P, ∀ y ∈ opinions q π P, 0 ≤ lam x y) ∧
  ∀ x ∈ opinions q π P, ∀ t, (ν x + ∑ y ∈ opinions q π P, lam y x) * x t =
    mass q π P x * truth q π P x t + ∑ y ∈ opinions q π P, lam x y * y t

end

/-! ## Measures of accuracy and hinges -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- The opinions about a question with answers in `κ`: nonnegative coordinates with sum one. -/
def simplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {x | (∀ t, 0 ≤ x t) ∧ ∑ t, x t = 1}

/-- A proper measure of accuracy, not necessarily strictly proper. -/
def Proper (a : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ x ∈ simplex κ, ∀ y ∈ simplex κ, payoff (a y) x ≤ payoff (a x) x

/-- The function `φ` has the slope `g x` at every opinion `x`: the affine function with slope `g x` that
touches `φ` at `x` is nowhere above it. -/
def HasSlopes (φ : (κ → ℝ) → ℝ) (g : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ x ∈ simplex κ, ∀ y ∈ simplex κ, φ x + payoff (g x) (fun t => y t - x t) ≤ φ y

end

section

variable {κ : Type*} [Fintype κ]

/-- What the best option is worth, by the lights of the opinion `x`. -/
noncomputable def bestWorth {n : ℕ} (o : Fin (n + 1) → κ → ℝ) (x : κ → ℝ) : ℝ :=
  univ.sup' ⟨0, mem_univ _⟩ fun i => payoff (o i) x

/-- A hinge. -/
noncomputable def hinge (a : κ → ℝ) (t : ℝ) (x : κ → ℝ) : ℝ := max 0 (payoff a x - t)

/-- On the opinions, `f` is a sum of hinges with nonnegative weights and an affine function. -/
def IsHingeSum (f : (κ → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → κ → ℝ) (t : Fin n → ℝ) (b : κ → ℝ) (d : ℝ),
    (∀ i, 0 ≤ c i) ∧ ∀ x : κ → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      f x = ∑ i, c i * hinge (a i) (t i) x + (payoff b x + d)

end

/-! ## The greatest loss -/

/-- Lambert's function `W` for arguments `y ≥ 0`: the `w ≥ 0` with `w e^w = y`. -/
noncomputable def lambertW (y : ℝ) : ℝ := sSup {w | 0 ≤ w ∧ w * exp w ≤ y}

/-- The losses: your expectation of an option less that of following, over all finite frames with a
question with `N` cells in which every problem with at most `k` options is passed, all problems about
the question with payoffs in `[0, 1]`, all recommended strategies that depend only on the marginal,
and all options. -/
def losses (N k : ℕ) : Set ℝ :=
  {x | ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω),
    Function.Surjective q ∧ ValueQK k q π P ∧
    ∃ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n) (j : Fin n),
      (∀ i, QMeasurable q (O i)) ∧ (∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) ∧
      DependsOnMarginal q P S ∧ Recommended P O S ∧
      x = expect π (O j) - expect π (follow O S)}

/-- The least upper bound of the losses. -/
noncomputable def worstLoss (N k : ℕ) : ℝ := sSup (losses N k)

/-! ## Section 1: the four conditions -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- **Proposition 1**, first part (`binary`). Value about a question implies marginal Value, marginal
Value implies the same for problems with at most two options, and this implies trust about the question.
-/
theorem proposition_binary {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (ValueQ q π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → ValueQK 2 q π P) ∧
      (ValueQK 2 q π P → TotalTrustQ q π P) := by
  sorry

end

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Proposition 1**, second part (`binary`). Under trust about the question, a recommended strategy for
two options is safe if it chooses the same index at all points of indifference. -/
theorem proposition_binary_converse {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    {O : Fin 2 → Ω → ℝ} {S : Ω → Fin 2} (hO : ∀ i, QMeasurable q (O i)) (hrec : Recommended P O S)
    (htie : ∀ v w, expect (P v) (O 0) = expect (P v) (O 1) →
      expect (P w) (O 0) = expect (P w) (O 1) → S v = S w) (j : Fin 2) :
    expect π (O j) ≤ expect π (follow O S) := by
  sorry

end

/-! ## Section 2: four points and three cells -/

/-- **Theorem 2** (`counter`), with the numbers of the example. The worlds are `0, 1, 2, 3`, and the
cells are `{0}`, `{1, 3}` and `{2}`. Trust about the question holds, and with at most two options every
recommended strategy is safe, however it breaks ties. With the three options, at every world the expert
has a unique best option, and following is worth `-18` while the last option is worth `0`. So marginal
Value and Value fail, also with unique recommendations. -/
theorem theorem_counter : ∃ (π : Credence (Fin 4)) (P : Frame (Fin 4)) (O : Fin 3 → Fin 4 → ℝ)
    (S : Fin 4 → Fin 3),
    π.w = ![1 / 5, 4 / 15, 2 / 15, 2 / 5] ∧
    (P 0).w = ![1, 0, 0, 0] ∧ (P 1).w = ![0, 1 / 3, 1 / 6, 1 / 2] ∧
    (P 2).w = ![0, 0, 1, 0] ∧ (P 3).w = ![3 / 11, 0, 2 / 11, 6 / 11] ∧
    O = ![![-228, -117, 693, -117], ![18, -213, 711, -213], ![0, 0, 0, 0]] ∧ S = ![1, 0, 1, 1] ∧
    TotalTrustQ (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    ValueQK 2 (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    (∀ n ≤ 2, ∀ (O' : Fin n → Fin 4 → ℝ) (S' : Fin 4 → Fin n),
      (∀ i, QMeasurable (![0, 1, 2, 1] : Fin 4 → Fin 3) (O' i)) → Recommended P O' S' →
      ∀ j, expect π (O' j) ≤ expect π (follow O' S')) ∧
    (∀ i, QMeasurable (![0, 1, 2, 1] : Fin 4 → Fin 3) (O i)) ∧ StrictlyRecommended P O S ∧
    expect π (follow O S) = -18 ∧ expect π (O 2) = 0 ∧
    ¬ ValueQMarginal (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    ¬ ValueQStrict (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    ¬ ValueQ (![0, 1, 2, 1] : Fin 4 → Fin 3) π P := by
  sorry

/-- **Theorem 2** (`counter`), last sentence. With the constant `-1` in place of `0`, in the same frame,
the expert's three expected values are distinct at every world. Following is worth `-18` and the last
option `-1`, so the loss is `17`. -/
theorem theorem_counter_distinct : ∃ (π : Credence (Fin 4)) (P : Frame (Fin 4)) (O : Fin 3 → Fin 4 → ℝ)
    (S : Fin 4 → Fin 3),
    π.w = ![1 / 5, 4 / 15, 2 / 15, 2 / 5] ∧
    (P 0).w = ![1, 0, 0, 0] ∧ (P 1).w = ![0, 1 / 3, 1 / 6, 1 / 2] ∧
    (P 2).w = ![0, 0, 1, 0] ∧ (P 3).w = ![3 / 11, 0, 2 / 11, 6 / 11] ∧
    O = ![![-228, -117, 693, -117], ![18, -213, 711, -213], ![-1, -1, -1, -1]] ∧ S = ![1, 0, 1, 1] ∧
    TotalTrustQ (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧ ValueQK 2 (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    (∀ i, QMeasurable (![0, 1, 2, 1] : Fin 4 → Fin 3) (O i)) ∧
    (∀ w, Function.Injective fun i => expect (P w) (O i)) ∧ StrictlyRecommended P O S ∧
    expect π (follow O S) = -18 ∧ expect π (O 2) = -1 := by
  sorry

/-- Section 2, positive probabilities. The same example with an expert who gives every world positive
probability: each credence is replaced by `99/100` of it plus `1/100` of the agent's. The paper says this
for every small enough weight; here the weight is `1/100`. -/
theorem counter_positive : ∃ (π : Credence (Fin 4)) (P : Frame (Fin 4)) (O : Fin 3 → Fin 4 → ℝ)
    (S : Fin 4 → Fin 3),
    π.w = ![1 / 5, 4 / 15, 2 / 15, 2 / 5] ∧
    (∀ w v, (P w).w v = (1 - 1 / 100) * (![![1, 0, 0, 0], ![0, 1 / 3, 1 / 6, 1 / 2], ![0, 0, 1, 0],
      ![3 / 11, 0, 2 / 11, 6 / 11]] : Fin 4 → Fin 4 → ℝ) w v + 1 / 100 * π.w v) ∧
    O = ![![-228, -117, 693, -117], ![18, -213, 711, -213], ![-1, -1, -1, -1]] ∧ S = ![1, 0, 1, 1] ∧
    (∀ w, 0 < π.w w) ∧ (∀ w v, 0 < (P w).w v) ∧
    TotalTrustQ (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧ ValueQK 2 (![0, 1, 2, 1] : Fin 4 → Fin 3) π P ∧
    (∀ i, QMeasurable (![0, 1, 2, 1] : Fin 4 → Fin 3) (O i)) ∧
    (∀ w, Function.Injective fun i => expect (P w) (O i)) ∧ StrictlyRecommended P O S ∧
    expect π (follow O S) = -18 ∧ expect π (O 2) = -1 := by
  sorry

/-! ## Section 3: when trust suffices -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Theorem 3** (`line`). If the expert's opinions about the question all lie on an affine line, trust
about the question and marginal Value are equivalent. -/
theorem theorem_line {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (p d t : Ω → ℝ)
    (hline : ∀ w u, cellCred q (P w) u = p u + t w * d u) :
    TotalTrustQ q π P ↔ ValueQMarginal q π P := by
  sorry

/-- **Theorem 3** (`line`), last sentence. This includes the questions with at most two cells. -/
theorem theorem_line_two_cells [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : (univ.image q).card ≤ 2) : TotalTrustQ q π P ↔ ValueQMarginal q π P := by
  sorry

/-- **Lemma 4** (`meas`). Under trust about the question, a recommended marginal strategy for options
about the question is safe if the payoff of following is also about the question. -/
theorem lemma_meas {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hF : QMeasurable q (follow O S)) (hS : DependsOnMarginal q P S) (hrec : Recommended P O S)
    (j : Fin n) : expect π (O j) ≤ expect π (follow O S) := by
  sorry

/-- **Theorem 5** (`joint`). Trust about `Q⁺` implies marginal Value about `Q`, which implies trust about
`Q`. -/
theorem theorem_joint {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (TotalTrustQ (qPlus q P) π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → TotalTrustQ q π P) := by
  sorry

end

section

variable {Ω : Type*} [Fintype Ω]

/-- **Theorem 5** (`joint`), the partition into singletons. Trust about it is Total Trust, and Value and
marginal Value about it are Value for strategies that respect beliefs. -/
theorem theorem_joint_singletons (π : Credence Ω) (P : Frame Ω) :
    (TotalTrustQ (id : Ω → Ω) π P ↔ TotalTrust π P) ∧ (ValueQ (id : Ω → Ω) π P ↔ Value π P) ∧
      (ValueQMarginal (id : Ω → Ω) π P ↔ Value π P) := by
  sorry

/-- **Theorem 5** (`joint`), last sentence (Dorst et al. 2021, Theorem 2.2). Total Trust and Value for
strategies that respect beliefs are equivalent. -/
theorem theorem_global {π : Credence Ω} {P : Frame Ω} : TotalTrust π P ↔ Value π P := by
  sorry

end

/-- Section 3, the first example about ties, with two cells. Trust about the question holds. A
recommended strategy that respects beliefs is worth `-1/8`, and both options are worth `0`. So Value
fails. -/
theorem example_tie : ∃ (π : Credence (Fin 3)) (P : Frame (Fin 3)) (O : Fin 2 → Fin 3 → ℝ)
    (S : Fin 3 → Fin 2),
    π.w = ![1 / 4, 1 / 2, 1 / 4] ∧ (P 0).w = ![1 / 2, 1 / 2, 0] ∧ (P 1).w = ![0, 1 / 2, 1 / 2] ∧
    (P 2).w = ![0, 0, 1] ∧ O = ![![0, 0, 0], ![1 / 2, -1 / 2, 1 / 2]] ∧ S = ![0, 1, 1] ∧
    TotalTrustQ (![true, false, true] : Fin 3 → Bool) π P ∧
    ((∀ i, QMeasurable (![true, false, true] : Fin 3 → Bool) (O i)) ∧ RespectsBeliefs P S ∧
      Recommended P O S ∧ expect π (follow O S) = -(1 / 8) ∧ ∀ i, expect π (O i) = 0) ∧
    ¬ ValueQ (![true, false, true] : Fin 3 → Bool) π P := by
  sorry

/-- Section 3, the second example about ties. The cells are `{0, 1}` and `{2}`. Here `Q⁺` is `Q`, trust
about it holds, and the payoff of following is about the question. The strategy respects beliefs, but it
does not depend only on the opinion about the question, and it is worth `-1/2` while the first option is
worth `0`. -/
theorem example_tie_two : ∃ (π : Credence (Fin 3)) (P : Frame (Fin 3)) (O : Fin 2 → Fin 3 → ℝ)
    (S : Fin 3 → Fin 2),
    π.w = ![1 / 4, 1 / 4, 1 / 2] ∧ (P 0).w = ![1 / 2, 0, 1 / 2] ∧ (P 1).w = ![1 / 2, 0, 1 / 2] ∧
    (P 2).w = ![0, 1 / 2, 1 / 2] ∧ O = ![![0, 0, 0], ![1, 1, -1]] ∧ S = ![0, 0, 1] ∧
    (∀ v w, qPlus (![true, true, false] : Fin 3 → Bool) P v =
      qPlus (![true, true, false] : Fin 3 → Bool) P w ↔
      (![true, true, false] : Fin 3 → Bool) v = (![true, true, false] : Fin 3 → Bool) w) ∧
    TotalTrustQ (qPlus (![true, true, false] : Fin 3 → Bool) P) π P ∧
    (∀ i, QMeasurable (![true, true, false] : Fin 3 → Bool) (O i)) ∧
    QMeasurable (![true, true, false] : Fin 3 → Bool) (follow O S) ∧ RespectsBeliefs P S ∧
    Recommended P O S ∧ expect π (follow O S) = -(1 / 2) ∧ expect π (O 0) = 0 := by
  sorry

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Corollary 6** (`minimal`). If trust about the question holds and marginal Value fails, there are at
least four worlds, the question has at least three cells, and the opinions do not lie on a line. The same
holds if there is a loss with unique recommendations. -/
theorem corollary_min [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    (hV : ¬ ValueQMarginal q π P ∨ ¬ ValueQStrict q π P) : 4 ≤ Fintype.card Ω ∧ 3 ≤ (univ.image q).card ∧
      ¬ ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u := by
  sorry

end

/-! ## Section 4: a criterion for marginal Value -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- **Theorem 7** (`flow`; Morris and Shin 1997, Theorem 3.1). Marginal Value holds if and only if there
are nonnegative numbers `ν x` and `lam x y`, for the expert's opinions `x` and `y`, with the balance
condition. -/
theorem theorem_flow {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∃ ν lam, IsFlow q π P ν lam := by
  sorry

/-- Section 4. If the expert has `n` opinions about the question at worlds of positive weight, then
marginal Value for problems with at most `n + 1` options implies marginal Value. -/
theorem enough_options {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQK ((opinions q π P).card + 1) q π P) : ValueQMarginal q π P := by
  sorry

end

/-- Section 4. Trust about a question does not imply marginal Value for problems with at most two
options. Here the question has three cells and the expert four opinions. The pair of the options `0` and
`(-3, 1, 1)`, with a recommended strategy that depends only on the opinion, is worth `-1/5` against `0`.
-/
theorem trust_not_two : ∃ (π : Credence (Fin 3 × Fin 4)) (P : Frame (Fin 3 × Fin 4))
    (S : Fin 3 × Fin 4 → Fin 2),
    (∀ w, marg Prod.fst (P w) = (![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 3 / 8, 3 / 8],
      ![1 / 4, 1 / 4, 1 / 2]] : Fin 4 → Fin 3 → ℝ) w.2) ∧
    (∀ a i, π.w (a, i) = (![![1 / 5, 1 / 10, 1 / 10], ![0, 3 / 20, 1 / 20], ![1 / 10, 1 / 20, 1 / 20],
      ![0, 1 / 20, 3 / 20]] : Fin 4 → Fin 3 → ℝ) i a) ∧
    TotalTrustQ Prod.fst π P ∧ ¬ ValueQK 2 Prod.fst π P ∧
    DependsOnMarginal Prod.fst P S ∧
    Recommended P (fun i w => (![![0, 0, 0], ![-3, 1, 1]] : Fin 2 → Fin 3 → ℝ) i w.1) S ∧
    expect π (follow (fun i w => (![![0, 0, 0], ![-3, 1, 1]] : Fin 2 → Fin 3 → ℝ) i w.1) S) = -(1 / 5) := by
  sorry

/-! ## Section 5: from k to k + 1 -/

/-- **Theorem 8** (`next`), for questions with `N ≥ 3` cells; the paper has `N = 3`. For every `k ≥ 1`
there is an expert who passes every problem with at most `k` options, for all recommended strategies that
respect beliefs and so also for the marginal ones, while in some problem with `k + 1` options the only
recommended strategy is worth less than one of the options. For `k ≥ 2` the expert has `2k` opinions. -/
theorem theorem_next {k N : ℕ} (hk : 1 ≤ k) (hN : 3 ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω)
      (O : Fin (k + 1) → Ω → ℝ) (S : Ω → Fin (k + 1)) (j : Fin (k + 1)),
      Function.Surjective q ∧ Introspective P ∧ (2 ≤ k → (opinions q π P).card = 2 * k) ∧
      (∀ w, marg q (P w) ∈ opinions q π P) ∧ ValueQK k q π P ∧ ValueQKBeliefs k q π P ∧
      ¬ ValueQK (k + 1) q π P ∧ (∀ i, QMeasurable q (O i)) ∧
      StrictlyRecommended P O S ∧ (∀ T, Recommended P O T ↔ T = S) ∧
      expect π (follow O S) < expect π (O j) := by
  sorry

/-! ## Section 6: a loss approaching one half -/

/-- **Theorem 9** (`half`), for questions with `N ≥ 3` cells; the paper has `N = 3`. For every `k`, also
`0` and `1`, and every `ε > 0` there is an expert who passes every problem with at most `k` options, for
all recommended strategies that respect beliefs, and a menu of more than `k` options with payoffs in `[0,
1]` in which the strictly recommended strategy loses at least `1/2 - ε`. -/
theorem theorem_half {N : ℕ} (hN : 3 ≤ N) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω),
      Function.Surjective q ∧ ValueQK k q π P ∧ ValueQKBeliefs k q π P ∧
      ∃ (n : ℕ) (O : Fin n → Ω → ℝ) (S : Ω → Fin n) (j : Fin n), k < n ∧
        (∀ i, QMeasurable q (O i)) ∧ (∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) ∧ StrictlyRecommended P O S ∧
        1 / 2 - ε ≤ expect π (O j) - expect π (follow O S) := by
  sorry

/-! ## Section 7: an upper bound for three cells -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Theorem 10** (`upper`). For a question with three cells, if marginal Value holds for at most two
options, then in every finite menu of options about the question with payoffs in `[0, 1]`, every
recommended strategy, however it breaks ties, loses at most `1/z` against any option, for every `z ≥ 1`
with `z log z ≤ 1/2`. In particular it loses less than `0.7035`. -/
theorem theorem_upper {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω} (h : ValueQK 2 q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hb : ∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) (hS : Recommended P O S) (j : Fin n) :
    (∀ z : ℝ, 1 ≤ z → z * Real.log z ≤ 1 / 2 → expect π (O j) - expect π (follow O S) ≤ 1 / z) ∧
      expect π (O j) - expect π (follow O S) < 0.7035 := by
  sorry

/-- Section 7. In Theorem 10 trust about the question is enough. -/
theorem upper_of_trust {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hb : ∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) (hS : Recommended P O S) (j : Fin n) :
    (∀ z : ℝ, 1 ≤ z → z * Real.log z ≤ 1 / 2 → expect π (O j) - expect π (follow O S) ≤ 1 / z) ∧
      expect π (O j) - expect π (follow O S) < 0.7035 := by
  sorry

end

/-- Section 7. For `y ≥ 0` the number `lambertW y` is the only `w ≥ 0` with `w e^w = y`. -/
theorem lambertW_eq {y : ℝ} (hy : 0 ≤ y) :
    (0 ≤ lambertW y ∧ lambertW y * exp (lambertW y) = y) ∧
      ∀ w, 0 ≤ w → w * exp w = y → w = lambertW y := by
  sorry

/-- Section 7. For every `k ≥ 2` the least upper bound `L_k` of the losses, for questions with three
cells, lies between `1/2` and `2 W(1/2) < 0.7035`. -/
theorem worst_loss_bounds {k : ℕ} (hk : 2 ≤ k) :
    IsLUB (losses 3 k) (worstLoss 3 k) ∧ 1 / 2 ≤ worstLoss 3 k ∧
      worstLoss 3 k ≤ 2 * lambertW (1 / 2) ∧ 2 * lambertW (1 / 2) < 0.7035 := by
  sorry

/-! ## Results that are only in draft 6 of the paper -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- Only in draft 6, Section 2. Marginal Value implies strict Value. (That Value implies marginal Value
is in Proposition 1.) -/
theorem value_chain {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (ValueQ q π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → ValueQStrict q π P) := by
  sorry

/-- Only in draft 6, Section 6, Remark. Strict Value implies trust. -/
theorem strict_value_trust {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : ValueQStrict q π P) :
    TotalTrustQ q π P := by
  sorry

end

/-- Only in draft 6, Section 3. The expert of the counterexample can be replaced by one who is certain of
their own credences. -/
theorem introspective_variant : ∃ (π : Credence (Fin 3 × Fin 4)) (P : Frame (Fin 3 × Fin 4)),
    Introspective P ∧ TotalTrustQ Prod.fst π P ∧ ¬ ValueQStrict Prod.fst π P := by
  sorry

/-- Only in draft 6, Proposition 4. With three answers, the function `x ↦ max_i x(O_i)` of the
counterexample is not a pointwise limit, on the opinions, of sums of hinges with nonnegative weights and
affine functions. The limit may be along any filter. -/
theorem proposition_hinge {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → (Fin 3 → ℝ) → ℝ}
    (hf : ∀ i, IsHingeSum (f i)) :
    ¬ ∀ x : Fin 3 → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      Tendsto (fun i => f i x) l
        (𝓝 (bestWorth (![![-228, -117, 693], ![18, -213, 711], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) x)) := by
  sorry

section

variable {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 4. The proper measures of accuracy are those that score the opinion `x` at
the answer `t` by `φ(x) + g_x · (t - x)`, for a convex function `φ` on the opinions with slopes `g_x`. -/
theorem proper_iff_slopes [DecidableEq κ] {a : (κ → ℝ) → κ → ℝ} :
    Proper a ↔ ∃ (φ : (κ → ℝ) → ℝ) (g : (κ → ℝ) → κ → ℝ),
      ConvexOn ℝ (simplex κ) φ ∧ HasSlopes φ g ∧ ∀ x ∈ simplex κ, ∀ t,
        a x t = φ x + payoff (g x) (fun u => (Pi.single t 1 : κ → ℝ) u - x u) := by
  sorry

end

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Proposition 5. Marginal Value holds if and only if, by every proper measure of
accuracy, the expert's opinion about the question is expected to be at least as accurate as one's own. -/
theorem proposition_acc {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∀ a : (κ → ℝ) → κ → ℝ, Proper a →
      expect π (fun w => a (marg q π) (q w)) ≤ expect π (fun w => a (marg q (P w)) (q w)) := by
  sorry

end

/-- Only in draft 6, Theorem 7 and Appendix. The bounds on the greatest loss for questions with `N ≥ 3`
cells, where the upper bound is `(N - 1) W(1/(N - 1))`. -/
theorem theorem_half_cells {N k : ℕ} (hN : 3 ≤ N) (hk : 2 ≤ k) :
    1 / 2 ≤ worstLoss N k ∧ worstLoss N k ≤ (N - 1) * lambertW (1 / (N - 1)) := by
  sorry

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 5. If one is calibrated to the expert, nothing is lost against a fixed
option. -/
theorem calibrated_value {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : Calibrated q π P) :
    ValueQMarginal q π P := by
  sorry

end

/-- Only in draft 6, Section 5. Two calibrated sources, whose opinions `x i` and `y i` about a question
with three answers have the weights `μ i` and `ν i`. If acting on the first is at least as good as acting
on the second in every problem with `k` options, then in every problem with payoffs in `[0, 1]` it is
worse by at most `8/√k`. (A problem with fewer options is one with `k` options, some repeated.) -/
theorem calibrated_sources {I J : Type*} [Fintype I] [Fintype J] {μ : I → ℝ} {ν : J → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1) {x : I → Fin 3 → ℝ}
    {y : J → Fin 3 → ℝ} (hy : ∀ i u, 0 ≤ y i u) (hy1 : ∀ i, ∑ u, y i u = 1) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ o : Fin k → Fin 3 → ℝ, ∀ (S : I → Fin k) (T : J → Fin k),
      (∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i)) →
      (∀ i l, payoff (o l) (y i) ≤ payoff (o (T i)) (y i)) →
      ∑ i, ν i * payoff (o (T i)) (y i) ≤ ∑ i, μ i * payoff (o (S i)) (x i))
    {n : ℕ} {o : Fin n → Fin 3 → ℝ} (ho0 : ∀ l u, 0 ≤ o l u) (ho1 : ∀ l u, o l u ≤ 1)
    {S : I → Fin n} (hS : ∀ i l, payoff (o l) (x i) ≤ payoff (o (S i)) (x i)) {T : J → Fin n} :
    ∑ i, ν i * payoff (o (T i)) (y i) - 8 / √k ≤ ∑ i, μ i * payoff (o (S i)) (x i) := by
  sorry

/-- Only in draft 6, Example 10. Value about the question holds, and trust about `Q⁺` fails. -/
theorem example_left : ∃ (π : Credence (Fin 3)) (P : Frame (Fin 3)),
    π.w = ![4 / 21, 8 / 21, 3 / 7] ∧ (P 0).w = ![1 / 3, 2 / 3, 0] ∧ (P 1).w = ![1 / 3, 2 / 3, 0] ∧
    (P 2).w = ![0, 8 / 17, 9 / 17] ∧ ValueQ (![true, false, false] : Fin 3 → Bool) π P ∧
    ¬ TotalTrustQ (qPlus (![true, false, false] : Fin 3 → Bool) P) π P := by
  sorry

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 6. If the expert is certain of their own opinion about the question, trust
about `Q⁺` is calibration. -/
theorem certain_expert {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hP : ∀ v w, 0 < (P w).w v → marg q (P v) = marg q (P w)) :
    TotalTrustQ (qPlus q P) π P ↔ Calibrated q π P := by
  sorry

/-- Only in draft 6, Section 7. In the condition, the expected number of visits to `x` is the weight of
`x` plus what leaves it, the starting probabilities sum to one, and the average starting point is one's
own opinion. -/
theorem flow_process {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) :
    (∀ x ∈ opinions q π P, ν x + ∑ y ∈ opinions q π P, lam y x =
      mass q π P x + ∑ y ∈ opinions q π P, lam x y) ∧
    ∑ x ∈ opinions q π P, ν x = 1 ∧ ∀ t, ∑ x ∈ opinions q π P, ν x * x t = marg q π t := by
  sorry

end

/-- Only in draft 6, Example 16. In Lemma 4, which is Theorem 8 of draft 6, it is not enough that the
strategy respects beliefs. In the same example trust about `Q⁺` holds and Value about the question fails.
-/
theorem example_tie_payoff : ∃ (π : Credence (Fin 4)) (P : Frame (Fin 4)) (O : Fin 3 → Fin 4 → ℝ)
    (S : Fin 4 → Fin 3),
    π.w = ![3 / 7, 0, 3 / 7, 1 / 7] ∧ (P 0).w = ![1 / 4, 1 / 4, 1 / 2, 0] ∧
    (P 1).w = ![1 / 4, 1 / 4, 1 / 2, 0] ∧ (P 2).w = ![1 / 2, 0, 1 / 2, 0] ∧
    (P 3).w = ![1 / 8, 1 / 8, 1 / 4, 1 / 2] ∧ O = ![![0, 0, 2, -1], ![1, 1, 1, -3], ![2, 2, -2, -3]] ∧
    S = ![0, 0, 1, 0] ∧ TotalTrustQ (![2, 2, 0, 1] : Fin 4 → Fin 3) π P ∧
    (∀ i, QMeasurable (![2, 2, 0, 1] : Fin 4 → Fin 3) (O i)) ∧
    QMeasurable (![2, 2, 0, 1] : Fin 4 → Fin 3) (follow O S) ∧ RespectsBeliefs P S ∧
    Recommended P O S ∧ expect π (follow O S) < expect π (O 0) ∧
    TotalTrustQ (qPlus (![2, 2, 0, 1] : Fin 4 → Fin 3) P) π P ∧
    ¬ ValueQ (![2, 2, 0, 1] : Fin 4 → Fin 3) π P := by
  sorry

end TrustingExpert
