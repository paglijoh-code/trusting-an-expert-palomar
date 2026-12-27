/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Joint
public import TrustingExpert.Converse
public import TrustingExpert.Ties

@[expose] public section

/-!
# What suffices, and how small a counterexample can be

* `totalTrustQ_qPlus_iff`: for an expert certain of their own opinion about the question, trust about the
  question and that opinion together amounts to calibration.
* `Left`: marginal Value, and even Value, about a question does not imply that trust.
* `counterexample_minimal`: a counterexample has at least four worlds, three cells and opinions that are
  not on a line.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- For the finest question marginal Value is Value. -/
theorem valueQMarginal_id (π : Credence Ω) (P : Frame Ω) :
    ValueQMarginal (id : Ω → Ω) π P ↔ Value π P :=
  ⟨fun h => value_of_totalTrust ((totalTrustQ_id π P).1 (totalTrustQ_of_valueQMarginal h)),
    fun h => ((valueQ_id π P).2 h).valueQMarginal⟩

/-! ### Calibration -/

theorem qPlus_eq_iff {q : Ω → κ} {P : Frame Ω} {v w : Ω} :
    qPlus q P v = qPlus q P w ↔ q v = q w ∧ marg q (P v) = marg q (P w) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := qPlus_eq h
    exact ⟨h1, marg_eq_iff.2 fun u => congrFun h2 u⟩
  · rintro ⟨h1, h2⟩
    simp only [qPlus, h1, Prod.mk.injEq, true_and]
    exact funext (marg_eq_iff.1 h2)

section Calibration

variable [Fintype κ]

/-- `π` is calibrated to the expert about the question: given that the expert's opinion is `x`, its own
is `x`. -/
def Calibrated (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) : Prop :=
  ∀ x ∈ opinions q π P, ∀ t, joint q π P x t / ∑ s, joint q π P x s = x t

theorem calibrated_iff {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    Calibrated q π P ↔ ∀ x ∈ opinions q π P, ∀ t,
      joint q π P x t = (∑ s, joint q π P x s) * x t := by
  refine forall₂_congr fun x hx => forall_congr' fun t => ?_
  rw [div_eq_iff (sum_joint_pos_iff.2 hx).ne', mul_comm]

/-- If `π` is calibrated to the expert, following loses nothing against a fixed option. -/
theorem Calibrated.valueQMarginal {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : Calibrated q π P) : ValueQMarginal q π P := by
  rw [calibrated_iff] at h
  refine valueQMarginal_iff_valueQK.2 fun k => valueQK_iff.2 fun n _ o s hs j => ?_
  refine sum_le_sum fun x hx => ?_
  have e : ∀ f : κ → ℝ, payoff f (joint q π P x) = (∑ s, joint q π P x s) * payoff f x := fun f => by
    simp only [payoff, mul_sum]
    exact sum_congr rfl fun t _ => by rw [h x hx t]; ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_left (hs x hx j) (sum_joint_pos_iff.2 hx).le

/-- What following a calibrated expert is worth depends only on the best payoffs `φ`. -/
theorem Calibrated.sum_eq {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : Calibrated q π P)
    (g : (κ → ℝ) → κ → ℝ) : ∑ x ∈ opinions q π P, payoff (g x) (joint q π P x) =
      ∑ x ∈ opinions q π P, (∑ s, joint q π P x s) * payoff (g x) x := by
  rw [calibrated_iff] at h
  refine sum_congr rfl fun x hx => ?_
  simp only [payoff, mul_sum]
  exact sum_congr rfl fun t _ => by rw [h x hx t]; ring

/-- **Trust about the question and the expert's opinion on it.** If the expert is certain of their own
opinion about the question at every world, `TT(Q⁺)` holds if and only if `π` is calibrated to the expert
about the question. -/
theorem totalTrustQ_qPlus_iff {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hP : ∀ v w, 0 < (P w).w v → marg q (P v) = marg q (P w)) :
    TotalTrustQ (qPlus q P) π P ↔ Calibrated q π P := by
  classical
  -- the expert's expectation of a quantity about the answer and the opinion
  have hE : ∀ (f : (κ → ℝ) → κ → ℝ) (w : Ω), expect (P w) (fun v => f (marg q (P v)) (q v)) =
      payoff (f (marg q (P w))) (marg q (P w)) := by
    intro f w
    rw [← expect_comp]
    refine sum_congr rfl fun v _ => ?_
    rcases ((P w).nonneg v).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · change _ * f (marg q (P v)) (q v) = _
      rw [hP v w h]
  rw [calibrated_iff]
  constructor
  · intro h r hr
    have key : ∀ o : κ → ℝ, (∑ s, joint q π P r s) * payoff o r ≤ payoff o (joint q π P r) := by
      intro o
      let f : (κ → ℝ) → κ → ℝ := fun x t => if x = r then o t - payoff o r + 1 else 0
      have hf : ∀ w, expect (P w) (fun v => f (marg q (P v)) (q v)) =
          if marg q (P w) = r then 1 else 0 := by
        intro w
        rw [hE]
        by_cases hw : marg q (P w) = r
        · simp only [f, hw, ite_true]
          have := opinions_sum hr
          simp only [payoff, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, this]
          ring
        · simp only [f, hw, ite_false]
          simp [payoff]
      have h1 := tt_sum h (X := fun v => f (marg q (P v)) (q v)) (fun v w e => by
        obtain ⟨e1, e2⟩ := qPlus_eq_iff.1 e
        simp only [e1, e2]) 1 (univ.filter fun w => marg q (P w) = r) (fun w _ => by
          rw [hf]
          by_cases hw : marg q (P w) = r <;> simp [hw])
      have e1 : π.pr (univ.filter fun w => marg q (P w) = r) = ∑ s, joint q π P r s := by
        have := sum_joint q π P fun x _ => if x = r then 1 else 0
        unfold Credence.pr
        rw [sum_filter]
        simp only [mul_ite, mul_one, mul_zero] at this
        rw [this, sum_eq_single_of_mem r hr fun x _ hx => by simp [payoff, hx]]
        simp [payoff]
      have e2 : ∑ w ∈ univ.filter (fun w => marg q (P w) = r), π.w w * f (marg q (P w)) (q w) =
          payoff (fun t => o t - payoff o r + 1) (joint q π P r) := by
        rw [sum_filter]
        have := sum_joint q π P f
        rw [sum_eq_single_of_mem r hr fun x _ hx => by simp [payoff, f, hx]] at this
        have e3 : f r = fun t => o t - payoff o r + 1 := by simp [f]
        rw [e3] at this
        rw [← this]
        refine sum_congr rfl fun w _ => ?_
        by_cases hw : marg q (P w) = r <;> simp [f, hw]
      rw [e1, e2] at h1
      have e4 : payoff (fun t => o t - payoff o r + 1) (joint q π P r) =
          payoff o (joint q π P r) - payoff o r * ∑ s, joint q π P r s + ∑ s, joint q π P r s := by
        simp only [payoff, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, one_mul, ← mul_sum]
      rw [e4] at h1
      linarith
    intro t
    have h1 := key (Pi.single t 1)
    have h2 := key (-Pi.single t 1)
    simp only [payoff, Pi.neg_apply, neg_mul, sum_neg_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true] at h1 h2
    linarith
  · intro h X hX t hpos
    -- write `X` through the answer and the opinion
    let f : (κ → ℝ) → κ → ℝ := fun x s =>
      if hx : ∃ v, marg q (P v) = x ∧ q v = s then X hx.choose else 0
    have hXf : X = fun v => f (marg q (P v)) (q v) := by
      funext v
      have hv : ∃ u, marg q (P u) = marg q (P v) ∧ q u = q v := ⟨v, rfl, rfl⟩
      simp only [f, hv, dite_true]
      exact hX _ _ (qPlus_eq_iff.2 ⟨hv.choose_spec.2.symm, hv.choose_spec.1.symm⟩)
    unfold condExpect
    rw [le_div_iff₀ hpos]
    have hg := sum_joint q π P fun x s => if t ≤ payoff (f x) x then f x s - t else 0
    have hl : ∑ w, π.w w * (if t ≤ payoff (f (marg q (P w))) (marg q (P w))
        then f (marg q (P w)) (q w) - t else 0) =
        ∑ w ∈ expectAtLeast P X t, π.w w * X w - t * π.pr (expectAtLeast P X t) := by
      unfold Credence.pr
      rw [mul_sum, ← sum_sub_distrib, expectAtLeast, sum_filter]
      refine sum_congr rfl fun w _ => ?_
      have e : expect (P w) X = payoff (f (marg q (P w))) (marg q (P w)) := by
        conv_lhs => rw [hXf]
        exact hE f w
      rw [e]
      have e' : X w = f (marg q (P w)) (q w) := congrFun hXf w
      rw [e']
      by_cases hw : t ≤ payoff (f (marg q (P w))) (marg q (P w))
      · simp only [hw, ite_true]; ring
      · simp only [hw, ite_false, mul_zero]
    rw [hl] at hg
    have hr : 0 ≤ ∑ x ∈ opinions q π P,
        payoff (fun s => if t ≤ payoff (f x) x then f x s - t else 0) (joint q π P x) := by
      refine sum_nonneg fun x hx => ?_
      by_cases ht : t ≤ payoff (f x) x
      · simp only [ht, ite_true]
        have e : payoff (fun s => f x s - t) (joint q π P x) =
            (∑ s, joint q π P x s) * (payoff (f x) x - t) := by
          have e0 : payoff (fun s => f x s - t) x = payoff (f x) x - t := by
            simp only [payoff, sub_mul, sum_sub_distrib, ← mul_sum, opinions_sum hx, mul_one]
          rw [← e0]
          simp only [payoff, mul_sum]
          exact sum_congr rfl fun s _ => by rw [h x hx s]; ring
        rw [e]
        exact mul_nonneg (sum_joint_pos_iff.2 hx).le (sub_nonneg.2 ht)
      · simp only [ht, ite_false]
        simp [payoff]
    linarith

end Calibration

/-! ### Trust about the question and the opinion is not necessary -/

namespace Left

open Tie3 (mk3)

/-- The question: cells `{0}` and `{1, 2}`. -/
def q : Fin 3 → Bool := ![true, false, false]

/-- The expert's credence at each world. -/
noncomputable def P : Frame (Fin 3) :=
  ![mk3 (1/3) (2/3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 (1/3) (2/3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 0 (8/17) (9/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The agent's credence. -/
noncomputable def π : Credence (Fin 3) :=
  mk3 (4/21) (8/21) (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Value about the question holds. -/
theorem valueQ : ValueQ q π P := by
  intro n O S hO hS hrec j
  have h01 : S 1 = S 0 := hS 1 0 rfl
  have h12 : ∀ i, O i 2 = O i 1 := fun i => hO i 2 1 (by simp [q])
  have a := hrec 0 j
  have b := hrec 2 j
  simp only [expect, Fin.sum_univ_three, h12] at a b
  simp only [expect, follow, Fin.sum_univ_three, h12, h01]
  simp [P, π, mk3] at a b ⊢
  linarith

/-- The question together with the expert's opinion on it separates all the worlds. -/
theorem qPlus_injective : Function.Injective (qPlus q P) := by
  intro v w h
  obtain ⟨h1, h2⟩ := qPlus_eq h
  have h3 := congrFun h2 0
  unfold cellCred at h3
  rw [sum_filter, sum_filter, Fin.sum_univ_three, Fin.sum_univ_three] at h3
  fin_cases v <;> fin_cases w <;> simp [q, P, mk3] at h1 h3 ⊢

/-- Trust about the question and the expert's opinion on it fails: take the quantity `(-2, 1, 0)` and the
threshold `8/17`. -/
theorem not_totalTrustQ_qPlus : ¬ TotalTrustQ (qPlus q P) π P := by
  intro h
  have := tt_sum h (X := ![-2, 1, 0]) (fun v w e => congrArg _ (qPlus_injective e)) (8 / 17) {2}
    (fun w _ => by
      fin_cases w <;> simp [expect, Fin.sum_univ_three, P, mk3] <;> norm_num)
  simp [Credence.pr, π, mk3] at this
  norm_num at this

end Left

/-! ### The size of a counterexample -/

/-- If the question has at most two cells, the expert's opinions lie on a line. -/
theorem collinear_of_card_le_two [DecidableEq κ] {q : Ω → κ} (P : Frame Ω)
    (h : (univ.image q).card ≤ 2) :
    ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨a⟩⟩
  · exact ⟨0, 0, 0, fun w => isEmptyElim w⟩
  refine ⟨fun u => if q u = q a then 0 else 1, fun u => if q u = q a then 1 else -1,
    fun w => cellCred q (P w) a, fun w u => ?_⟩
  by_cases hu : q u = q a
  · simp only [hu, ite_true, zero_add, mul_one]
    unfold cellCred
    rw [hu]
  · simp only [hu, ite_false]
    have hcell : ∀ v, q v = q u ↔ ¬ q v = q a := by
      intro v
      refine ⟨fun e => by rw [e]; exact hu, fun e => ?_⟩
      by_contra hne
      have h3 : ({q a, q u, q v} : Finset κ) ⊆ univ.image q := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
      have h4 : ({q a, q u, q v} : Finset κ).card = 3 :=
        card_eq_three.2 ⟨_, _, _, Ne.symm hu, Ne.symm e, Ne.symm hne, rfl⟩
      have := card_le_card h3
      omega
    have h1 := sum_filter_add_sum_filter_not univ (fun v => q v = q a) (P w).w
    rw [(P w).sum_one] at h1
    have e1 : cellCred q (P w) a = ∑ v ∈ univ.filter (fun v => q v = q a), (P w).w v := by
      unfold cellCred; congr
    have e2 : cellCred q (P w) u = ∑ v ∈ univ.filter (fun v => ¬ q v = q a), (P w).w v := by
      unfold cellCred
      exact sum_congr (by ext v; simp [hcell]) fun _ _ => rfl
    rw [e1, e2]
    linarith

/-- **The counterexample is as small as it can be.** If Total Trust about a question holds and marginal
Value about it fails, there are at least four worlds, the question has at least three cells, and the
expert's opinions about it do not all lie on a line. -/
theorem counterexample_minimal [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : TotalTrustQ q π P) (hV : ¬ ValueQMarginal q π P) :
    4 ≤ Fintype.card Ω ∧ 3 ≤ (univ.image q).card ∧
      ¬ ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u := by
  classical
  have hline : ¬ ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u :=
    fun ⟨p, d, t, e⟩ => hV (valueQMarginal_of_collinear h p d t e)
  have hcells : 3 ≤ (univ.image q).card := by
    by_contra hlt
    exact hline (collinear_of_card_le_two P (by omega))
  refine ⟨?_, hcells, hline⟩
  by_contra hlt
  have hle : (univ.image q).card ≤ Fintype.card Ω := card_image_le
  have hinj : Function.Injective q := by
    have := card_image_iff.1 (le_antisymm card_image_le
      (show (univ : Finset Ω).card ≤ (univ.image q).card by rw [card_univ]; omega))
    exact fun v w e => this (mem_coe.2 (mem_univ v)) (mem_coe.2 (mem_univ w)) e
  exact hV (valueQMarginal_of_totalTrustQ_qPlus fun X _ t =>
    h X (fun v w e => congrArg X (hinj e)) t)

/-- The same bounds for failures of strict Value. -/
theorem counterexample_minimal_strict [DecidableEq κ] {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    [Fintype κ] (h : TotalTrustQ q π P) (hV : ¬ ValueQStrict q π P) :
    4 ≤ Fintype.card Ω ∧ 3 ≤ (univ.image q).card ∧
      ¬ ∃ p d t : Ω → ℝ, ∀ w u, cellCred q (P w) u = p u + t w * d u :=
  counterexample_minimal h fun h' => hV h'.valueQStrict

/-! ### More on the second example about ties -/

namespace Tie4

open QRelative (mk4)

/-- The agent's credence, with the weight `3/7` divided between worlds 0 and 1. -/
noncomputable def split (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 3 / 7) : Credence (Fin 4) :=
  mk4 (3/7 - a) a (3/7) (1/7) (by linarith) h0 (by norm_num) (by norm_num) (by ring)

/-- The weight `3/7` may be divided between worlds 0 and 1 in any way. -/
theorem split_failure (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 3 / 7) :
    TotalTrustQ q (split a h0 h1) P ∧
      expect (split a h0 h1) (follow O S) = 2 / 7 ∧ expect (split a h0 h1) (O 0) = 5 / 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (congr_joint (q := q) (π := π) (P := P) (q' := q) (π' := split a h0 h1) (P' := P) ?_).1]
    · exact totalTrustQ
    · have hm : marg q (P 1) = marg q (P 0) := rfl
      funext x t
      simp only [joint, sum_filter, Fin.sum_univ_four, hm]
      by_cases hx : marg q (P 0) = x
      · simp only [hx, true_and]
        fin_cases t <;> simp [q, π, split, mk4]
      · simp [hx, show (split a h0 h1).w 2 = π.w 2 from rfl,
          show (split a h0 h1).w 3 = π.w 3 from rfl]
        congr
  · simp [expect, follow, Fin.sum_univ_four, split, mk4, S, O]; ring
  · simp [expect, Fin.sum_univ_four, split, mk4, O]; norm_num

/-- Each cell of the question lies within a single opinion of the expert, so the question together with
that opinion is the same question. -/
theorem qPlus_eq_iff_q (v w : Fin 4) : qPlus q P v = qPlus q P w ↔ q v = q w := by
  refine ⟨fun h => (qPlus_eq h).1, fun h => ?_⟩
  rw [TrustingExpert.qPlus_eq_iff]
  refine ⟨h, ?_⟩
  fin_cases v <;> fin_cases w <;> first | exact absurd h (by decide) | rfl

/-- Trust about the question and the expert's opinion on it does not imply Value about the question. -/
theorem qPlus_not_valueQ : TotalTrustQ (qPlus q P) π P ∧ ¬ ValueQ q π P := by
  refine ⟨fun X hX t => totalTrustQ X (fun v w e => hX v w ((qPlus_eq_iff_q v w).2 e)) t, fun h => ?_⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := failure
  exact absurd (h 3 O S h1 h3 h4 0) (not_le.2 h5)

end Tie4

end TrustingExpert
