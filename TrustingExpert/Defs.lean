/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib

@[expose] public section

/-!
# Trusting an expert about a question: definitions

The setting is that of K. Dorst, B. A. Levinstein, B. Salow, B. E. Husic and B. Fitelson, "Deference
Done Better", Philosophical Perspectives 35 (2021). There is a finite set `Ω` of worlds, a prior `π`
and an expert who has a credence function `P w` at each world `w`. A question is a partition of `Ω`,
given here by a map `q : Ω → κ` whose fibres are the cells.

An instance of Total Trust counts only when its condition has positive prior probability. Worlds may
have prior probability zero, and recommendations are asked at every world, also at those.
-/

open Finset

namespace TrustingExpert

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

theorem DependsOnMarginal.respectsBeliefs {q : Ω → κ} {P : Frame Ω} {n : ℕ} {S : Ω → Fin n}
    (h : DependsOnMarginal q P S) : RespectsBeliefs P S := fun v w e => h v w fun u => by rw [e]

theorem ValueQKBeliefs.valueQK {k : ℕ} {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQKBeliefs k q π P) : ValueQK k q π P :=
  fun n hn O S hO hS => h n hn O S hO hS.respectsBeliefs

end TrustingExpert
