/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert

@[expose] public section

/-!
# Proved solution

The theorems of `Challenge.lean`, with the same statements, proved from the library `TrustingExpert`.
-/

namespace TrustingExpert

open Finset Filter Topology
open Real (exp)

/-! ## Section 1: the four conditions -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- **Proposition 1**, first part (`binary`). Value about a question implies marginal Value, marginal
Value implies the same for problems with at most two options, and this implies trust about the question.
-/
theorem proposition_binary {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (ValueQ q π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → ValueQK 2 q π P) ∧
      (ValueQK 2 q π P → TotalTrustQ q π P) :=
  ⟨ValueQ.valueQMarginal, fun h n _ O S hO hS hR => h n O S hO hS hR, totalTrustQ_of_valueQK_two⟩

end

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Proposition 1**, second part (`binary`). Under trust about the question, a recommended strategy for
two options is safe if it chooses the same index at all points of indifference. -/
theorem proposition_binary_converse {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    {O : Fin 2 → Ω → ℝ} {S : Ω → Fin 2} (hO : ∀ i, QMeasurable q (O i)) (hrec : Recommended P O S)
    (htie : ∀ v w, expect (P v) (O 0) = expect (P v) (O 1) →
      expect (P w) (O 0) = expect (P w) (O 1) → S v = S w) (j : Fin 2) :
    expect π (O j) ≤ expect π (follow O S) :=
  two_options h hO hrec htie j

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
    ¬ ValueQ (![0, 1, 2, 1] : Fin 4 → Fin 3) π P :=
  ⟨QRelative.π, QRelative.P, QRelative.O, QRelative.S, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    QRelative.totalTrustQ, QRelative.valueQK_two, QRelative.safe_two, QRelative.robust_failure.1,
    QRelative.robust_failure.2.2.1, QRelative.worths.1, QRelative.worths.2.2.2,
    fun h => QRelative.not_valueQStrict h.valueQStrict, QRelative.not_valueQStrict,
    QRelative.conjecture_fails.2⟩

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
    expect π (follow O S) = -18 ∧ expect π (O 2) = -1 :=
  ⟨QRelative.π, QRelative.P, QRelative.O', QRelative.S, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    QRelative.totalTrustQ, QRelative.valueQK_two, QRelative.variant⟩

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
    expect π (follow O S) = -18 ∧ expect π (O 2) = -1 :=
  ⟨QRelative.π, Positive.P, QRelative.O', QRelative.S, rfl,
    fun w v => by rw [Positive.eq_mix]; fin_cases w <;> rfl, rfl, rfl,
    Positive.counterexample.1, Positive.counterexample.2.1,
    totalTrustQ_of_valueQK_two Positive.counterexample.2.2.1, Positive.counterexample.2.2⟩

/-! ## Section 3: when trust suffices -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Theorem 3** (`line`). If the expert's opinions about the question all lie on an affine line, trust
about the question and marginal Value are equivalent. -/
theorem theorem_line {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (p d t : Ω → ℝ)
    (hline : ∀ w u, cellCred q (P w) u = p u + t w * d u) :
    TotalTrustQ q π P ↔ ValueQMarginal q π P :=
  ⟨fun h => valueQMarginal_of_collinear h p d t hline, totalTrustQ_of_valueQMarginal⟩

/-- **Theorem 3** (`line`), last sentence. This includes the questions with at most two cells. -/
theorem theorem_line_two_cells [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : (univ.image q).card ≤ 2) : TotalTrustQ q π P ↔ ValueQMarginal q π P := by
  obtain ⟨p, d, t, hl⟩ := collinear_of_card_le_two P h
  exact ⟨fun hT => valueQMarginal_of_collinear hT p d t hl, totalTrustQ_of_valueQMarginal⟩

/-- **Lemma 4** (`meas`). Under trust about the question, a recommended marginal strategy for options
about the question is safe if the payoff of following is also about the question. -/
theorem lemma_meas {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hF : QMeasurable q (follow O S)) (hS : DependsOnMarginal q P S) (hrec : Recommended P O S)
    (j : Fin n) : expect π (O j) ≤ expect π (follow O S) :=
  follow_ge h hO hF hS hrec j

/-- **Theorem 5** (`joint`). Trust about `Q⁺` implies marginal Value about `Q`, which implies trust about
`Q`. -/
theorem theorem_joint {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    (TotalTrustQ (qPlus q P) π P → ValueQMarginal q π P) ∧ (ValueQMarginal q π P → TotalTrustQ q π P) :=
  ⟨valueQMarginal_of_totalTrustQ_qPlus, totalTrustQ_of_valueQMarginal⟩

end

section

variable {Ω : Type*} [Fintype Ω]

/-- **Theorem 5** (`joint`), the partition into singletons. Trust about it is Total Trust, and Value and
marginal Value about it are Value for strategies that respect beliefs. -/
theorem theorem_joint_singletons (π : Credence Ω) (P : Frame Ω) :
    (TotalTrustQ (id : Ω → Ω) π P ↔ TotalTrust π P) ∧ (ValueQ (id : Ω → Ω) π P ↔ Value π P) ∧
      (ValueQMarginal (id : Ω → Ω) π P ↔ Value π P) :=
  ⟨totalTrustQ_id π P, valueQ_id π P, valueQMarginal_id π P⟩

/-- **Theorem 5** (`joint`), last sentence (Dorst et al. 2021, Theorem 2.2). Total Trust and Value for
strategies that respect beliefs are equivalent. -/
theorem theorem_global {π : Credence Ω} {P : Frame Ω} : TotalTrust π P ↔ Value π P :=
  totalTrust_iff_value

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
    ¬ ValueQ (![true, false, true] : Fin 3 → Bool) π P :=
  ⟨Tie3.π, Tie3.P, Tie3.O, Tie3.S, rfl, rfl, rfl, rfl, rfl, rfl, Tie3.totalTrustQ, Tie3.failure,
    Tie3.not_valueQ⟩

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
    Recommended P O S ∧ expect π (follow O S) = -(1 / 2) ∧ expect π (O 0) = 0 :=
  ⟨Tie5.π, Tie5.P, Tie5.O, Tie5.S, rfl, rfl, rfl, rfl, rfl, rfl, Tie5.qPlus_eq_iff_q,
    Tie5.totalTrustQ_qPlus, Tie5.failure⟩

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- **Corollary 6** (`minimal`). If trust about the question holds and marginal Value fails, there are at
least four worlds, the question has at least three cells, and the opinions do not lie on a line. The same
holds if there is a loss with unique recommendations. -/
theorem corollary_min [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P)
    (hV : ¬ ValueQMarginal q π P ∨ ¬ ValueQStrict q π P) : 4 ≤ Fintype.card Ω ∧ 3 ≤ (univ.image q).card ∧
      ¬ ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u :=
  counterexample_minimal h
    (hV.elim id fun h1 h2 => h1 h2.valueQStrict)

end

/-! ## Section 4: a criterion for marginal Value -/

section

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- **Theorem 7** (`flow`; Morris and Shin 1997, Theorem 3.1). Marginal Value holds if and only if there
are nonnegative numbers `ν x` and `lam x y`, for the expert's opinions `x` and `y`, with the balance
condition. -/
theorem theorem_flow {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∃ ν lam, IsFlow q π P ν lam :=
  valueQMarginal_iff_flow

/-- Section 4. If the expert has `n` opinions about the question at worlds of positive weight, then
marginal Value for problems with at most `n + 1` options implies marginal Value. -/
theorem enough_options {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQK ((opinions q π P).card + 1) q π P) : ValueQMarginal q π P :=
  valueQMarginal_of_card le_rfl h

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
    expect π (follow (fun i w => (![![0, 0, 0], ![-3, 1, 1]] : Fin 2 → Fin 3 → ℝ) i w.1) S) = -(1 / 5) :=
  ⟨Gap.π, Gap.P, fun w => Gap.s w.2, Gap.marg_P, fun _ _ => rfl, Gap.totalTrustQ, Gap.not_valueQK_two,
    Gap.failure.2.2.1, Gap.failure.2.2.2.1, Gap.failure.2.2.2.2.1⟩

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
  obtain ⟨Ω, i, q, π, P, O, S, j, hq, hI, hc, hm, hV, hO, hS, hT, hl⟩ := exists_tower_cells hk hN
  exact ⟨Ω, i, q, π, P, O, S, j, hq, hI, hc, hm, hV.valueQK, hV, fun h =>
    (hl.trans_le (h _ le_rfl O S hO (hS.dependsOnMarginal hO) ((hT S).2 rfl) j)).false, hO, hS, hT, hl⟩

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
  obtain ⟨Ω, i, q, π, P, hq, hV, h⟩ := exists_half_loss_cells hN k hε
  exact ⟨Ω, i, q, π, P, hq, hV.valueQK, hV, h⟩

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
      expect π (O j) - expect π (follow O S) < 0.7035 :=
  have hT := totalTrustQ_of_valueQK_two h
  ⟨fun _ hz hzl => hT.loss_le_three hO hb hS j hz hzl, hT.loss_lt_three hO hb hS j⟩

/-- Section 7. In Theorem 10 trust about the question is enough. -/
theorem upper_of_trust {q : Ω → Fin 3} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hb : ∀ i w, 0 ≤ O i w ∧ O i w ≤ 1) (hS : Recommended P O S) (j : Fin n) :
    (∀ z : ℝ, 1 ≤ z → z * Real.log z ≤ 1 / 2 → expect π (O j) - expect π (follow O S) ≤ 1 / z) ∧
      expect π (O j) - expect π (follow O S) < 0.7035 :=
  ⟨fun _ hz hzl => h.loss_le_three hO hb hS j hz hzl, h.loss_lt_three hO hb hS j⟩

end

/-- Section 7. For `y ≥ 0` the number `lambertW y` is the only `w ≥ 0` with `w e^w = y`. -/
theorem lambertW_eq {y : ℝ} (hy : 0 ≤ y) :
    (0 ≤ lambertW y ∧ lambertW y * exp (lambertW y) = y) ∧
      ∀ w, 0 ≤ w → w * exp w = y → w = lambertW y :=
  ⟨lambertW_spec hy, fun _ h0 h => (lambertW_unique h0 h).symm⟩

/-- Section 7. For every `k ≥ 2` the least upper bound `L_k` of the losses, for questions with three
cells, lies between `1/2` and `2 W(1/2) < 0.7035`. -/
theorem worst_loss_bounds {k : ℕ} (hk : 2 ≤ k) :
    IsLUB (losses 3 k) (worstLoss 3 k) ∧ 1 / 2 ≤ worstLoss 3 k ∧
      worstLoss 3 k ≤ 2 * lambertW (1 / 2) ∧ 2 * lambertW (1 / 2) < 0.7035 :=
  ⟨isLUB_worstLoss le_rfl hk, worstLoss_three hk⟩

/-! ## Results that are only in draft 6 of the paper -/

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
