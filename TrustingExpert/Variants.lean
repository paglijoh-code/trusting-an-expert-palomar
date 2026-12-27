/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Counterexample
public import TrustingExpert.Minimal

@[expose] public section

/-!
# The counterexample for two options, and its variants

* `QRelative.safe_two`: in the counterexample every recommended strategy for at most two options is
  safe, however it breaks ties.
* `QRelative.variant`: with the constant `-1` in place of `0`, the expert's three expected values are
  distinct at every world, and the loss is `17`.
* `Positive`: the same with an expert who gives every world positive probability.
* `Gap`: trust about a question holds, and marginal Value fails for a problem with two options.
* `Tie5`: trust about `Q⁺` holds, and a recommended strategy that respects beliefs loses although its
  payoff is about the question.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- To show that every recommended strategy for at most two options is safe, however it breaks ties,
consider the difference `D` of the two options and the set `I` where the first is chosen. -/
theorem safe_two_of_difference {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ∀ (D : Ω → ℝ) (I : Ω → Bool), QMeasurable q D →
      (∀ w, I w = true → 0 ≤ expect (P w) D) → (∀ w, I w = false → expect (P w) D ≤ 0) →
      0 ≤ ∑ w, if I w = true then π.w w * D w else 0)
    {n : ℕ} (hn : n ≤ 2) {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hS : Recommended P O S) (j : Fin n) : expect π (O j) ≤ expect π (follow O S) := by
  classical
  by_cases hc : ∃ i, i ≠ j
  · obtain ⟨i, hij⟩ := hc
    have hor : ∀ l : Fin n, l = i ∨ l = j := fun l => by omega
    have h1 := h (fun w => O i w - O j w) (fun w => decide (S w = i))
      (fun v w e => by simp only [hO i v w e, hO j v w e])
      (fun w hw => by
        have h2 := hS w j
        rw [of_decide_eq_true hw] at h2
        rw [expect_sub]; linarith)
      (fun w hw => by
        have h2 := hS w i
        rw [(hor (S w)).resolve_left (of_decide_eq_false hw)] at h2
        rw [expect_sub]; linarith)
    have e : expect π (follow O S) - expect π (O j) =
        ∑ w, if decide (S w = i) = true then π.w w * (O i w - O j w) else 0 := by
      rw [← expect_sub, expect]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : S w = i
      · simp [follow, hw]
      · have h2 : follow O S w = O j w := by rw [follow, (hor (S w)).resolve_left hw]
        rw [h2]
        simp [hw]
    linarith
  · push Not at hc
    have h2 : follow O S = O j := funext fun w => by simp only [follow, hc (S w)]
    rw [h2]

/-- If every recommended strategy for at most two options is safe, the two-option test is passed. -/
theorem valueQK_two_of_safe {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ∀ n ≤ 2, ∀ (O : Fin n → Ω → ℝ) (S : Ω → Fin n), (∀ i, QMeasurable q (O i)) →
      Recommended P O S → ∀ j, expect π (O j) ≤ expect π (follow O S)) : ValueQK 2 q π P :=
  fun n hn O S hO _ hS => h n hn O S hO hS

namespace QRelative

/-- **Two options are safe in the counterexample**, however ties are broken. -/
theorem safe_two : ∀ n ≤ 2, ∀ (O : Fin n → Fin 4 → ℝ) (S : Fin 4 → Fin n),
    (∀ i, QMeasurable q (O i)) → Recommended P O S →
    ∀ j, expect π (O j) ≤ expect π (follow O S) := by
  intro n hn O S hO hS j
  refine safe_two_of_difference (q := q) (fun D I hD h1 h0 => ?_) hn hO hS j
  have h31 : D 3 = D 1 := hD 3 1 (by simp [q])
  have e0 : expect (P 0) D = D 0 := by simp [expect, Fin.sum_univ_four, P, mk4]
  have e1 : expect (P 1) D = (5/6) * D 1 + (1/6) * D 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h31]; ring
  have e2 : expect (P 2) D = D 2 := by simp [expect, Fin.sum_univ_four, P, mk4]
  have e3 : expect (P 3) D = (3/11) * D 0 + (6/11) * D 1 + (2/11) * D 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h31]; ring
  have w0 : π.w 0 = 1/5 := by simp [π, mk4]
  have w1 : π.w 1 = 4/15 := by simp [π, mk4]
  have w2 : π.w 2 = 2/15 := by simp [π, mk4]
  have w3 : π.w 3 = 2/5 := by simp [π, mk4]
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h0 0; have b1 := h0 1; have b2 := h0 2; have b3 := h0 3
  rw [e0] at a0 b0
  rw [e1] at a1 b1
  rw [e2] at a2 b2
  rw [e3] at a3 b3
  rw [Fin.sum_univ_four, w0, w1, w2, w3, h31]
  cases i0 : I 0 <;> cases i1 : I 1 <;> cases i2 : I 2 <;> cases i3 : I 3 <;>
    simp [i0, i1, i2, i3] at a0 a1 a2 a3 b0 b1 b2 b3 ⊢ <;> linarith

theorem valueQK_two : ValueQK 2 q π P := valueQK_two_of_safe safe_two

/-- The three options with the constant `-1` in place of `0`. -/
def O' : Fin 3 → Fin 4 → ℝ := ![![-228, -117, 693, -117], ![18, -213, 711, -213], ![-1, -1, -1, -1]]

theorem qMeasurable_O' : ∀ i, QMeasurable q (O' i) := by
  intro i v w h
  fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [q, O'] at h ⊢

theorem worths' : expect π (follow O' S) = -18 ∧ expect π (O' 2) = -1 := by
  constructor <;> simp [expect, follow, Fin.sum_univ_four, π, mk4, S, O'] <;> norm_num

theorem expectations' (w : Fin 4) (i : Fin 3) : expect (P w) (O' i) =
    (![![-228, 18, -1], ![18, -59, -1], ![693, 711, -1], ![0, 18, -1]] : Fin 4 → Fin 3 → ℝ) w i := by
  fin_cases w <;> fin_cases i <;> simp [expect, Fin.sum_univ_four, P, mk4, O'] <;> norm_num

/-- **The variant with strict rankings.** With the constant `-1` in place of `0` the expert's expected
values of the three options are distinct at every world, the recommendations are the same, and following
is worth `-18` against `-1`. -/
theorem variant : (∀ i, QMeasurable q (O' i)) ∧
    (∀ w, Function.Injective fun i => expect (P w) (O' i)) ∧ StrictlyRecommended P O' S ∧
    expect π (follow O' S) = -18 ∧ expect π (O' 2) = -1 := by
  refine ⟨qMeasurable_O', ?_, ?_, worths'⟩
  · intro w a b h
    simp only [expectations'] at h
    fin_cases w <;> fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; revert h; norm_num)
  · intro w j hj
    rw [expectations', expectations']
    fin_cases w <;> fin_cases j <;> simp [S] at hj ⊢ <;> norm_num

end QRelative

/-! ### Positive probabilities -/

namespace Positive

open QRelative (mk4 π q O' S)

/-- The expert's credence at each world: `99/100` of that in the counterexample and `1/100` of the
agent's. -/
noncomputable def P : Frame (Fin 4) :=
  ![mk4 (496/500) (1/375) (1/750) (1/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    mk4 (1/500) (499/1500) (499/3000) (499/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    mk4 (1/500) (1/375) (1487/1500) (1/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    mk4 (272/1000) (1/375) (68/375) (68/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]

/-- The credences are the mixtures of those in the counterexample. -/
theorem eq_mix (w v : Fin 4) :
    (P w).w v = (1 - 1 / 100) * (QRelative.P w).w v + 1 / 100 * π.w v := by
  fin_cases w <;> fin_cases v <;> simp [P, QRelative.P, π, mk4] <;> norm_num

theorem pos (w v : Fin 4) : 0 < (P w).w v := by
  fin_cases w <;> fin_cases v <;> simp [P, mk4]

theorem expect_eq (w : Fin 4) (X : Fin 4 → ℝ) :
    expect (P w) X = (1 - 1 / 100) * expect (QRelative.P w) X + 1 / 100 * expect π X := by
  simp only [expect, eq_mix, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

theorem safe_two : ∀ n ≤ 2, ∀ (O : Fin n → Fin 4 → ℝ) (S : Fin 4 → Fin n),
    (∀ i, QMeasurable q (O i)) → Recommended P O S →
    ∀ j, expect π (O j) ≤ expect π (follow O S) := by
  intro n hn O S hO hS j
  refine safe_two_of_difference (q := q) (fun D I hD h1 h0 => ?_) hn hO hS j
  have h31 : D 3 = D 1 := hD 3 1 (by simp [q])
  have e : expect π D = (1/5) * D 0 + (2/3) * D 1 + (2/15) * D 2 := by
    simp [expect, Fin.sum_univ_four, π, mk4, h31]; ring
  have e0 : expect (QRelative.P 0) D = D 0 := by
    simp [expect, Fin.sum_univ_four, QRelative.P, mk4]
  have e1 : expect (QRelative.P 1) D = (5/6) * D 1 + (1/6) * D 2 := by
    simp [expect, Fin.sum_univ_four, QRelative.P, mk4, h31]; ring
  have e2 : expect (QRelative.P 2) D = D 2 := by
    simp [expect, Fin.sum_univ_four, QRelative.P, mk4]
  have e3 : expect (QRelative.P 3) D = (3/11) * D 0 + (6/11) * D 1 + (2/11) * D 2 := by
    simp [expect, Fin.sum_univ_four, QRelative.P, mk4, h31]; ring
  have w0 : π.w 0 = 1/5 := by simp [π, mk4]
  have w1 : π.w 1 = 4/15 := by simp [π, mk4]
  have w2 : π.w 2 = 2/15 := by simp [π, mk4]
  have w3 : π.w 3 = 2/5 := by simp [π, mk4]
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h0 0; have b1 := h0 1; have b2 := h0 2; have b3 := h0 3
  rw [expect_eq, e, e0] at a0 b0
  rw [expect_eq, e, e1] at a1 b1
  rw [expect_eq, e, e2] at a2 b2
  rw [expect_eq, e, e3] at a3 b3
  rw [Fin.sum_univ_four, w0, w1, w2, w3, h31]
  cases i0 : I 0 <;> cases i1 : I 1 <;> cases i2 : I 2 <;> cases i3 : I 3 <;>
    simp only [i0, i1, i2, i3, reduceCtorEq, ite_true, ite_false, forall_const, false_implies]
      at a0 a1 a2 a3 b0 b1 b2 b3 ⊢ <;> linarith

theorem expectations (w : Fin 4) (i : Fin 3) : expect (P w) (O' i) =
    (1 - 1 / 100) * (![![-228, 18, -1], ![18, -59, -1], ![693, 711, -1], ![0, 18, -1]] :
      Fin 4 → Fin 3 → ℝ) w i + 1 / 100 * (![-(156 / 5), -(218 / 5), -1] : Fin 3 → ℝ) i := by
  rw [expect_eq, QRelative.expectations']
  congr 2
  fin_cases i <;> simp [expect, Fin.sum_univ_four, π, mk4, O'] <;> norm_num

/-- **The counterexample with positive probabilities.** The agent and the expert give every world
positive probability. Every recommended strategy for at most two options is safe. For three options about
the question, whose expected values are distinct at every world, following is worth `-18` against `-1`. -/
theorem counterexample : (∀ w, 0 < π.w w) ∧ (∀ w v, 0 < (P w).w v) ∧ ValueQK 2 q π P ∧
    (∀ i, QMeasurable q (O' i)) ∧ (∀ w, Function.Injective fun i => expect (P w) (O' i)) ∧
    StrictlyRecommended P O' S ∧ expect π (follow O' S) = -18 ∧ expect π (O' 2) = -1 := by
  refine ⟨fun w => ?_, pos, valueQK_two_of_safe safe_two, QRelative.qMeasurable_O', ?_, ?_,
    QRelative.worths'⟩
  · fin_cases w <;> simp [π, mk4]
  · intro w a b h
    simp only [expectations] at h
    fin_cases w <;> fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; revert h; norm_num)
  · intro w j hj
    rw [expectations, expectations]
    fin_cases w <;> fin_cases j <;> simp [S] at hj ⊢ <;> norm_num

end Positive

/-! ### Trust does not give Value for two options -/

namespace Gap

/-- The expert's four opinions. The third is the midpoint of the second and the fourth. -/
noncomputable def x : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/4, 1/4], ![1/4, 1/2, 1/4], ![1/4, 3/8, 3/8], ![1/4, 1/4, 1/2]]

/-- The weight of each opinion with each answer. -/
noncomputable def v : Fin 4 → Fin 3 → ℝ :=
  ![![1/5, 1/10, 1/10], ![0, 3/20, 1/20], ![1/10, 1/20, 1/20], ![0, 1/20, 3/20]]

theorem x_nonneg (i t) : 0 ≤ x i t := by
  fin_cases i <;> fin_cases t <;> simp [x] <;> norm_num

theorem x_sum (i) : ∑ t, x i t = 1 := by
  fin_cases i <;> simp [x, Fin.sum_univ_three] <;> norm_num

theorem v_nonneg (i t) : 0 ≤ v i t := by
  fin_cases i <;> fin_cases t <;> simp [v] <;> norm_num

theorem v_sum : ∑ i, ∑ t, v i t = 1 := by
  simp [v, Fin.sum_univ_three, Fin.sum_univ_four]; norm_num

/-- The expert. -/
noncomputable def P : Frame (Fin 3 × Fin 4) := dataFrame x x_nonneg x_sum

/-- The agent's credence. -/
noncomputable def π : Credence (Fin 3 × Fin 4) := dataPrior v v_nonneg v_sum

/-- The options `0` and `(-3, 1, 1)`. -/
def o : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![-3, 1, 1]]

/-- The second option is chosen at the third opinion only. -/
def s : Fin 4 → Fin 2 := ![0, 0, 1, 0]

theorem totalTrustQ : TotalTrustQ Prod.fst π P := by
  refine totalTrustQ_data fun d => ?_
  have e0 : payoff d (x 0) = 1/2 * d 0 + 1/4 * d 1 + 1/4 * d 2 := by
    simp [payoff, x, Fin.sum_univ_three]; ring
  have e1 : payoff d (x 1) = 1/4 * d 0 + 1/2 * d 1 + 1/4 * d 2 := by
    simp [payoff, x, Fin.sum_univ_three]; ring
  have e2 : payoff d (x 2) = 1/4 * d 0 + 3/8 * d 1 + 3/8 * d 2 := by
    simp [payoff, x, Fin.sum_univ_three]; ring
  have e3 : payoff d (x 3) = 1/4 * d 0 + 1/4 * d 1 + 1/2 * d 2 := by
    simp [payoff, x, Fin.sum_univ_three]; ring
  have f0 : payoff d (v 0) = 1/5 * d 0 + 1/10 * d 1 + 1/10 * d 2 := by
    simp [payoff, v, Fin.sum_univ_three]; ring
  have f1 : payoff d (v 1) = 3/20 * d 1 + 1/20 * d 2 := by
    simp [payoff, v, Fin.sum_univ_three]; ring
  have f2 : payoff d (v 2) = 1/10 * d 0 + 1/20 * d 1 + 1/20 * d 2 := by
    simp [payoff, v, Fin.sum_univ_three]; ring
  have f3 : payoff d (v 3) = 1/20 * d 1 + 3/20 * d 2 := by
    simp [payoff, v, Fin.sum_univ_three]; ring
  rw [Fin.sum_univ_four, e0, e1, e2, e3, f0, f1, f2, f3]
  split_ifs <;> linarith

theorem marg_P (p : Fin 3 × Fin 4) : marg Prod.fst (P p) = x p.2 := by
  funext t
  have h1 := expect_dataFrame (x := x) (h0 := x_nonneg) (h1 := x_sum) (Pi.single t 1) p
  have h2 := expect_comp (Prod.fst : Fin 3 × Fin 4 → Fin 3) (P p) (Pi.single t 1)
  rw [payoff_single] at h1 h2
  exact h2.symm.trans h1

/-- **Trust does not give Value for two options.** The expert is certain of their own credences. A
recommended strategy that depends only on the marginal is worth `-1/5` against `0`. -/
theorem failure : Introspective P ∧ (∀ i, QMeasurable Prod.fst fun w : Fin 3 × Fin 4 => o i w.1) ∧
    DependsOnMarginal Prod.fst P (fun w => s w.2) ∧
    Recommended P (fun i w => o i w.1) (fun w => s w.2) ∧
    expect π (follow (fun i w => o i w.1) fun w => s w.2) = -(1 / 5) ∧
    expect π (fun w => o 0 w.1) = 0 := by
  refine ⟨?_, fun i => qMeasurable_comp Prod.fst (o i), ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h2 : a.2 = b.2 := by
      by_contra hne
      simp [P, dataFrame, hne] at h
    simp only [P, dataFrame, h2]
  · rw [dependsOnMarginal_iff]
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    rw [marg_P, marg_P] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    clear h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [x] at h0; done) |
      (exfalso; norm_num [x] at h1)
  · rintro ⟨a, i⟩ l
    rw [show expect (P (a, i)) (fun w => o l w.1) = payoff (o l) (x i) from expect_dataFrame _ _,
      show expect (P (a, i)) (fun w => o (s i) w.1) = payoff (o (s i)) (x i) from
        expect_dataFrame _ _]
    fin_cases i <;> fin_cases l <;> simp [payoff, x, o, s, Fin.sum_univ_three] <;> norm_num
  · refine (expect_dataPrior (g0 := v_nonneg) (g1 := v_sum) fun i => o (s i)).trans ?_
    simp [payoff, v, o, s, Fin.sum_univ_three, Fin.sum_univ_four]
    norm_num
  · refine (expect_dataPrior (g0 := v_nonneg) (g1 := v_sum) fun _ => o 0).trans ?_
    simp [payoff, o, Fin.sum_univ_three]

theorem not_valueQK_two : ¬ ValueQK 2 Prod.fst π P := fun h => by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := failure
  have := h 2 le_rfl _ _ h1 h2 h3 0
  rw [h4, h5] at this
  norm_num at this

end Gap

/-! ### A third example about ties -/

namespace Tie5

open Tie3 (mk3)

/-- The question: cells `{0, 1}` and `{2}`. -/
def q : Fin 3 → Bool := ![true, true, false]

/-- The expert's credence at each world. The marginal is always `(1/2, 1/2)`. -/
noncomputable def P : Frame (Fin 3) :=
  ![mk3 (1/2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 (1/2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The agent's credence. -/
noncomputable def π : Credence (Fin 3) :=
  mk3 (1/4) (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The options `0` and `1` on the first cell, `-1` on the second. -/
def O : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 1, -1]]

/-- Option 0 on the first cell, option 1 on the second. -/
def S : Fin 3 → Fin 2 := ![0, 0, 1]

theorem expect_P {X : Fin 3 → ℝ} (hX : QMeasurable q X) (w : Fin 3) :
    expect (P w) X = expect π X := by
  have h : X 1 = X 0 := hX 1 0 (by simp [q])
  fin_cases w <;> simp [expect, Fin.sum_univ_three, P, π, mk3, h] <;> ring

/-- `Q⁺` is the same partition as `Q`. -/
theorem qPlus_eq_iff_q (v w : Fin 3) : qPlus q P v = qPlus q P w ↔ q v = q w := by
  classical
  rw [qPlus_eq_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, funext fun t => ?_⟩⟩
  have h1 := fun u : Fin 3 => expect_P (qMeasurable_comp q (Pi.single t (1 : ℝ))) u
  have h2 := fun u : Fin 3 => expect_comp q (P u) (Pi.single t 1)
  simp only [payoff_single] at h2
  rw [← h2, ← h2, h1, h1]

theorem totalTrustQ_qPlus : TotalTrustQ (qPlus q P) π P := by
  intro X hX t hpos
  have hq : QMeasurable q X := fun v w h => hX v w ((qPlus_eq_iff_q v w).2 h)
  have hm : ∀ w, w ∈ expectAtLeast P X t ↔ t ≤ expect π X := fun w => by
    rw [← expect_P hq w]
    simp [expectAtLeast]
  have hE : expectAtLeast P X t = univ := by
    by_contra hne
    have h1 : ¬ t ≤ expect π X := fun h => hne (eq_univ_iff_forall.2 fun w => (hm w).2 h)
    have h2 : expectAtLeast P X t = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => h1 ((hm w).1 hw)
    simp [h2, Credence.pr] at hpos
  have h3 : t ≤ expect π X := (hm 0).1 (by rw [hE]; exact mem_univ _)
  rw [hE]
  unfold condExpect Credence.pr
  rw [π.sum_one, div_one]
  exact h3

/-- A recommended strategy that respects beliefs, with a payoff about the question, is worth `-1/2`
against `0`. -/
theorem failure : (∀ i, QMeasurable q (O i)) ∧ QMeasurable q (follow O S) ∧ RespectsBeliefs P S ∧
    Recommended P O S ∧ expect π (follow O S) = -(1 / 2) ∧ expect π (O 0) = 0 := by
  have hO : ∀ i, QMeasurable q (O i) := by
    intro i v w h
    fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [q, O] at h ⊢
  refine ⟨hO, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp [q, O, S, follow] at h ⊢
  · intro x y h
    fin_cases x <;> fin_cases y <;>
    first
    | (simp [S]; done)
    | (exfalso; have := congrArg (fun c : Credence (Fin 3) => c.w 0) h
       simp [P, mk3] at this)
  · intro w j
    rw [expect_P (hO _), expect_P (hO _)]
    refine le_of_eq ?_
    have h0 : ∀ i, expect π (O i) = 0 := fun i => by
      fin_cases i
      · simp [expect, Fin.sum_univ_three, O]
      · simp [expect, Fin.sum_univ_three, π, mk3, O]
        norm_num
    rw [h0, h0]
  · simp [expect, follow, Fin.sum_univ_three, π, mk3, S, O]
  · simp [expect, Fin.sum_univ_three, O]

end Tie5

/-- The first example about ties with its numbers: following is worth `-1/8`, and both options `0`. -/
theorem Tie3.failure : (∀ i, QMeasurable Tie3.q (Tie3.O i)) ∧ RespectsBeliefs Tie3.P Tie3.S ∧
    Recommended Tie3.P Tie3.O Tie3.S ∧ expect Tie3.π (follow Tie3.O Tie3.S) = -(1 / 8) ∧
    ∀ i, expect Tie3.π (Tie3.O i) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i v w h
    fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [Tie3.q, Tie3.O] at h ⊢
  · intro x y h
    fin_cases x <;> fin_cases y <;>
    first
    | (simp [Tie3.S]; done)
    | (exfalso; have := congrArg (fun c : Credence (Fin 3) => c.w 0) h
       simp [Tie3.P, Tie3.mk3] at this)
  · intro w j
    fin_cases w <;> fin_cases j <;>
      simp [expect, Fin.sum_univ_three, Tie3.P, Tie3.mk3, Tie3.S, Tie3.O] <;> norm_num
  · simp [expect, follow, Fin.sum_univ_three, Tie3.π, Tie3.mk3, Tie3.S, Tie3.O]; norm_num
  · intro i
    fin_cases i
    · simp [expect, Fin.sum_univ_three, Tie3.O]
    · simp [expect, Fin.sum_univ_three, Tie3.π, Tie3.mk3, Tie3.O]
      norm_num

end TrustingExpert
