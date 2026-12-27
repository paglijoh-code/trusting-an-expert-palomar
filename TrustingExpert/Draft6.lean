/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Accuracy
public import TrustingExpert.Counterexample
public import TrustingExpert.Flow
public import TrustingExpert.Hinge
public import TrustingExpert.Loss
public import TrustingExpert.Minimal
public import TrustingExpert.Net
public import TrustingExpert.TwoOptions

@[expose] public section

/-!
# Results that are only in draft 6 of the paper

The preprint leaves these results out. They are proved here, in the library. `Challenge.lean` does not state
them, so the comparator does not check these statements.
-/

namespace TrustingExpert

open Finset Filter Topology

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- Only in draft 6, Section 2. Marginal Value implies strict Value. (That Value implies marginal Value
is in Proposition 1.) -/
theorem value_chain {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (ValueQ q π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → ValueQStrict q π P) :=
  ⟨ValueQ.valueQMarginal, ValueQMarginal.valueQStrict⟩

/-- Only in draft 6, Section 6, Remark. Strict Value implies trust. -/
theorem strict_value_trust {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : ValueQStrict q π P) :
    TotalTrustQ q π P :=
  totalTrustQ_of_valueQStrict h

end

/-- Only in draft 6, Section 3. The expert of the counterexample can be replaced by one who is certain of
their own credences. -/
theorem introspective_variant : ∃ (π : Credence (Fin 3 × Fin 4)) (P : Frame (Fin 3 × Fin 4)),
    Introspective P ∧ TotalTrustQ Prod.fst π P ∧ ¬ ValueQStrict Prod.fst π P :=
  QRelative.introspective_variant

/-- Only in draft 6, Proposition 4. With three answers, the function `x ↦ max_i x(O_i)` of the
counterexample is not a pointwise limit, on the opinions, of sums of hinges with nonnegative weights and
affine functions. The limit may be along any filter. -/
theorem proposition_hinge {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → (Fin 3 → ℝ) → ℝ}
    (hf : ∀ i, IsHingeSum (f i)) :
    ¬ ∀ x : Fin 3 → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      Tendsto (fun i => f i x) l
        (𝓝 (bestWorth (![![-228, -117, 693], ![18, -213, 711], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) x)) :=
  bestWorth_not_limit hf

section

variable {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 4. The proper measures of accuracy are those that score the opinion `x` at
the answer `t` by `φ(x) + g_x · (t - x)`, for a convex function `φ` on the opinions with slopes `g_x`. -/
theorem proper_iff_slopes [DecidableEq κ] {a : (κ → ℝ) → κ → ℝ} :
    Proper a ↔ ∃ (φ : (κ → ℝ) → ℝ) (g : (κ → ℝ) → κ → ℝ),
      ConvexOn ℝ (simplex κ) φ ∧ HasSlopes φ g ∧ ∀ x ∈ simplex κ, ∀ t,
        a x t = φ x + payoff (g x) (fun u => (Pi.single t 1 : κ → ℝ) u - x u) :=
  proper_iff

end

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Proposition 5. Marginal Value holds if and only if, by every proper measure of
accuracy, the expert's opinion about the question is expected to be at least as accurate as one's own. -/
theorem proposition_acc {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∀ a : (κ → ℝ) → κ → ℝ, Proper a →
      expect π (fun w => a (marg q π) (q w)) ≤ expect π (fun w => a (marg q (P w)) (q w)) :=
  valueQMarginal_iff_accuracy

end

/-- Only in draft 6, Theorem 7 and Appendix. The bounds on the greatest loss for questions with `N ≥ 3`
cells, where the upper bound is `(N - 1) W(1/(N - 1))`. -/
theorem theorem_half_cells {N k : ℕ} (hN : 3 ≤ N) (hk : 2 ≤ k) :
    1 / 2 ≤ worstLoss N k ∧ worstLoss N k ≤ (N - 1) * lambertW (1 / (N - 1)) :=
  worstLoss_bounds hN hk

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 5. If one is calibrated to the expert, nothing is lost against a fixed
option. -/
theorem calibrated_value {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : Calibrated q π P) :
    ValueQMarginal q π P :=
  h.valueQMarginal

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
    ∑ i, ν i * payoff (o (T i)) (y i) - 8 / √k ≤ ∑ i, μ i * payoff (o (S i)) (x i) :=
  calibrated_loss_le_rate hμ hν hν1 hy hy1 hk0 hk ho0 ho1 hS

/-- Only in draft 6, Example 10. Value about the question holds, and trust about `Q⁺` fails. -/
theorem example_left : ∃ (π : Credence (Fin 3)) (P : Frame (Fin 3)),
    π.w = ![4 / 21, 8 / 21, 3 / 7] ∧ (P 0).w = ![1 / 3, 2 / 3, 0] ∧ (P 1).w = ![1 / 3, 2 / 3, 0] ∧
    (P 2).w = ![0, 8 / 17, 9 / 17] ∧ ValueQ (![true, false, false] : Fin 3 → Bool) π P ∧
    ¬ TotalTrustQ (qPlus (![true, false, false] : Fin 3 → Bool) P) π P :=
  ⟨Left.π, Left.P, rfl, rfl, rfl, rfl, Left.valueQ, Left.not_totalTrustQ_qPlus⟩

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- Only in draft 6, Section 6. If the expert is certain of their own opinion about the question, trust
about `Q⁺` is calibration. -/
theorem certain_expert {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hP : ∀ v w, 0 < (P w).w v → marg q (P v) = marg q (P w)) :
    TotalTrustQ (qPlus q P) π P ↔ Calibrated q π P :=
  totalTrustQ_qPlus_iff hP

/-- Only in draft 6, Section 7. In the condition, the expected number of visits to `x` is the weight of
`x` plus what leaves it, the starting probabilities sum to one, and the average starting point is one's
own opinion. -/
theorem flow_process {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) :
    (∀ x ∈ opinions q π P, ν x + ∑ y ∈ opinions q π P, lam y x =
      mass q π P x + ∑ y ∈ opinions q π P, lam x y) ∧
    ∑ x ∈ opinions q π P, ν x = 1 ∧ ∀ t, ∑ x ∈ opinions q π P, ν x * x t = marg q π t :=
  ⟨fun _ hx => h.visits hx, h.sum_start, h.start⟩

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
    ¬ ValueQ (![2, 2, 0, 1] : Fin 4 → Fin 3) π P :=
  ⟨Tie4.π, Tie4.P, Tie4.O, Tie4.S, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Tie4.totalTrustQ,
    Tie4.failure.1, Tie4.failure.2.1, Tie4.failure.2.2.1, Tie4.failure.2.2.2.1, Tie4.failure.2.2.2.2,
    Tie4.qPlus_not_valueQ⟩

end TrustingExpert
