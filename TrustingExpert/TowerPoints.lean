/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Flow
public import TrustingExpert.Data

@[expose] public section

/-!
# The opinions and weights behind the tower

For `K = n + 2` options there are `2K` opinions in a triangle: `K + 1` points `q_i` on a parabola and
`K - 1` points `r_i` just below the inner ones. The weights come from a process of the kind in Morris
and Shin's theorem, changed a little at one point.
-/

open Finset

namespace TrustingExpert.Tower

/-- The opinions `q_i` (left) and `r_i` (right). -/
abbrev Pt (n : ℕ) := Fin (n + 3) ⊕ Fin (n + 1)

/-- The moves of the process. -/
abbrev Edge (n : ℕ) := Fin (n + 2) ⊕ (Fin (n + 1) ⊕ Fin (n + 1))

/-- Where a move starts. -/
def src (n : ℕ) : Edge n → Pt n :=
  Sum.elim (fun j => .inl j.succ) (Sum.elim (fun i => .inl i.succ.castSucc) fun i => .inl i.succ.succ)

/-- Where a move ends. -/
def tgt (n : ℕ) : Edge n → Pt n :=
  Sum.elim (fun j => .inl j.castSucc) (Sum.elim (fun i => .inr i) fun i => .inr i)

/-- The first plane coordinate of `q_i`. -/
def sig (n i : ℕ) : ℝ := 2 * i - (n + 2)

/-- The scale at which everything fits into the triangle. -/
def scale (n : ℕ) : ℝ := (n + 2) ^ 2 + 2 * n + 8

/-- The point of the triangle with plane coordinates `s`, `t`. -/
noncomputable def emb (n : ℕ) (s t : ℝ) : Fin 3 → ℝ :=
  ![(s + (n + 3)) / scale n, (t + 2) / scale n, 1 - (s + t + n + 5) / scale n]

/-- The opinions. -/
noncomputable def pt (n : ℕ) : Pt n → Fin 3 → ℝ :=
  Sum.elim (fun i => emb n (sig n i) (sig n i ^ 2))
    fun i => emb n (sig n (i + 1)) (sig n (i + 1) ^ 2 - 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem one_le_scale (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ### Options as affine functions in the plane -/

/-- The coefficient of the first plane coordinate. -/
noncomputable def cs (n : ℕ) (o : Fin 3 → ℝ) : ℝ := (o 0 - o 2) / scale n

/-- The coefficient of the second plane coordinate. -/
noncomputable def ct (n : ℕ) (o : Fin 3 → ℝ) : ℝ := (o 1 - o 2) / scale n

/-- The constant term. -/
noncomputable def cc (n : ℕ) (o : Fin 3 → ℝ) : ℝ := o 2 + (n + 3) * cs n o + 2 * ct n o

theorem payoff_emb (n : ℕ) (o : Fin 3 → ℝ) (s t : ℝ) :
    payoff o (emb n s t) = cs n o * s + ct n o * t + cc n o := by
  have := (scale_pos n).ne'
  simp only [payoff, Fin.sum_univ_three, emb, cc, cs, ct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  ring

/-- The option with given coefficients. -/
noncomputable def opt (n : ℕ) (a b c : ℝ) : Fin 3 → ℝ :=
  ![a * scale n + (c - (n + 3) * a - 2 * b), b * scale n + (c - (n + 3) * a - 2 * b),
    c - (n + 3) * a - 2 * b]

theorem payoff_opt (n : ℕ) (a b c s t : ℝ) : payoff (opt n a b c) (emb n s t) = a * s + b * t + c := by
  have := (scale_pos n).ne'
  rw [payoff_emb]
  have h1 : cs n (opt n a b c) = a := by simp [cs, opt, this]
  have h2 : ct n (opt n a b c) = b := by simp [ct, opt, this]
  rw [cc, h1, h2]
  simp only [opt, Matrix.cons_val]
  ring

/-! ### The points are in the triangle -/

theorem sig_bounds (n : ℕ) {i : ℕ} (hi : i ≤ n + 2) : -(n + 2 : ℝ) ≤ sig n i ∧ sig n i ≤ n + 2 := by
  have h : (i : ℝ) ≤ n + 2 := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold sig
  constructor <;> linarith

theorem emb_ge (n : ℕ) {s t : ℝ} (hs : -(n + 2 : ℝ) ≤ s ∧ s ≤ n + 2)
    (ht : -1 ≤ t ∧ t ≤ (n + 2) ^ 2) (u : Fin 3) : (scale n)⁻¹ ≤ emb n s t u := by
  have h := scale_pos n
  rw [inv_eq_one_div]
  fin_cases u
  · simp only [emb, Fin.zero_eta, Matrix.cons_val_zero]
    exact div_le_div_of_nonneg_right (by linarith) h.le
  · simp only [emb, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_le_div_of_nonneg_right (by linarith) h.le
  · simp only [emb, Fin.reduceFinMk, Matrix.cons_val]
    rw [le_sub_iff_add_le, ← add_div, div_le_one h]
    unfold scale
    linarith [hs.2, ht.2]

theorem pt_ge (n : ℕ) (x : Pt n) (u : Fin 3) : (scale n)⁻¹ ≤ pt n x u := by
  rcases x with i | i
  · have h := sig_bounds n (i := i) (by omega)
    exact emb_ge n h ⟨by nlinarith, by nlinarith⟩ u
  · have h := sig_bounds n (i := i + 1) (by omega)
    exact emb_ge n (by exact_mod_cast h) ⟨by nlinarith, by nlinarith⟩ u

theorem pt_pos (n : ℕ) (x : Pt n) (u : Fin 3) : 0 < pt n x u :=
  lt_of_lt_of_le (inv_pos.2 (scale_pos n)) (pt_ge n x u)

theorem emb_sum (n : ℕ) (s t : ℝ) : ∑ u, emb n s t u = 1 := by
  simp only [Fin.sum_univ_three, emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem pt_sum (n : ℕ) (x : Pt n) : ∑ u, pt n x u = 1 := by
  rcases x with i | i <;> exact emb_sum n _ _

theorem pt_le_one (n : ℕ) (x : Pt n) (u : Fin 3) : pt n x u ≤ 1 := by
  rw [← pt_sum n x]
  exact single_le_sum (fun v _ => (pt_pos n x v).le) (mem_univ u)

theorem pt_injective (n : ℕ) : Function.Injective (pt n) := by
  have hs := (scale_pos n).ne'
  have key : ∀ a b c d : ℝ, emb n a b = emb n c d → a = c ∧ b = d := by
    intro a b c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [div_left_inj₀ hs] at h0 h1
    constructor <;> linarith
  have hsig : ∀ i j : ℕ, sig n i = sig n j → i = j := by
    intro i j h
    unfold sig at h
    have : (i : ℝ) = j := by linarith
    exact_mod_cast this
  rintro (i | i) (j | j) h
  · exact congrArg _ (Fin.ext (hsig _ _ (key _ _ _ _ h).1))
  · obtain ⟨h1, h2⟩ := key _ _ _ _ h
    rw [h1] at h2
    linarith
  · obtain ⟨h1, h2⟩ := key _ _ _ _ h
    rw [h1] at h2
    linarith
  · have := hsig (i + 1) (j + 1) (by exact_mod_cast (key _ _ _ _ h).1)
    exact congrArg _ (Fin.ext (by omega))

/-! ### The weights -/

/-- How much the process starts at each `q_i`. -/
noncomputable def big (n : ℕ) : ℝ := Fintype.card (Edge n) * scale n

/-- The weights, before they are scaled to sum to one. -/
noncomputable def wt (n : ℕ) (δ : ℝ) (x : Pt n) (u : Fin 3) : ℝ :=
  (if x.isLeft then big n * pt n x u else 0) + (∑ e, if tgt n e = x then pt n x u else 0) -
    (∑ e, if src n e = x then pt n (tgt n e) u else 0) - if x = .inr 0 then δ * pt n x u else 0

theorem wt_nonneg (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1) (x : Pt n) (u : Fin 3) : 0 ≤ wt n δ x u := by
  have h1 : 0 ≤ ∑ e, if tgt n e = x then pt n x u else 0 := sum_nonneg fun e _ => by
    split_ifs
    · exact (pt_pos n x u).le
    · exact le_rfl
  rcases x with i | i
  · have h2 : ∑ e, (if src n e = .inl i then pt n (tgt n e) u else 0) ≤ Fintype.card (Edge n) := by
      refine (sum_le_card_nsmul univ _ 1 fun e _ => ?_).trans (by simp)
      split_ifs
      · exact pt_le_one n _ u
      · exact zero_le_one
    have h3 : (Fintype.card (Edge n) : ℝ) ≤ big n * pt n (.inl i) u := by
      have := mul_le_mul_of_nonneg_left (pt_ge n (.inl i) u)
        (show 0 ≤ big n from mul_nonneg (Nat.cast_nonneg _) (scale_pos n).le)
      rwa [big, mul_assoc, mul_inv_cancel₀ (scale_pos n).ne', mul_one] at this
    simp only [wt, Sum.isLeft_inl, ite_true, reduceCtorEq, ite_false]
    linarith
  · have h2 : ∑ e, (if src n e = .inr i then pt n (tgt n e) u else 0) = 0 :=
      sum_eq_zero fun e _ => by rcases e with e | e | e <;> simp [src]
    have h3 : pt n (.inr i) u ≤ ∑ e, if tgt n e = .inr i then pt n (.inr i) u else 0 := by
      refine le_trans (le_of_eq ?_) (single_le_sum (fun e _ => ?_) (mem_univ (.inr (.inl i))))
      · simp [tgt]
      · split_ifs
        · exact (pt_pos n _ u).le
        · exact le_rfl
    have h4 := pt_pos n (.inr i) u
    simp only [wt, Sum.isLeft_inr, h2, Bool.false_eq_true, ite_false]
    split_ifs
    · nlinarith
    · linarith

/-- The sum behind every value computed from the weights: a term for each start, one for each move, and
the change at `r_1`. -/
theorem sum_wt (n : ℕ) (δ : ℝ) (g : Pt n → Fin 3 → ℝ) :
    ∑ x, payoff (g x) (wt n δ x) = big n * ∑ i, payoff (g (.inl i)) (pt n (.inl i)) +
      ∑ e, (payoff (g (tgt n e)) (pt n (tgt n e)) - payoff (g (src n e)) (pt n (tgt n e))) -
      δ * payoff (g (.inr 0)) (pt n (.inr 0)) := by
  have h : ∀ x, payoff (g x) (wt n δ x) =
      (if x.isLeft then big n * payoff (g x) (pt n x) else 0) +
      (∑ e, if tgt n e = x then payoff (g x) (pt n x) else 0) -
      (∑ e, if src n e = x then payoff (g x) (pt n (tgt n e)) else 0) -
      if x = .inr 0 then δ * payoff (g x) (pt n x) else 0 := by
    intro x
    have a1 : payoff (g x) (fun u => if x.isLeft then big n * pt n x u else 0) =
        if x.isLeft then big n * payoff (g x) (pt n x) else 0 := by
      split_ifs
      · simp only [payoff, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      · simp [payoff]
    have a2 : payoff (g x) (fun u => ∑ e, if tgt n e = x then pt n x u else 0) =
        ∑ e, if tgt n e = x then payoff (g x) (pt n x) else 0 := by
      simp only [payoff, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    have a3 : payoff (g x) (fun u => ∑ e, if src n e = x then pt n (tgt n e) u else 0) =
        ∑ e, if src n e = x then payoff (g x) (pt n (tgt n e)) else 0 := by
      simp only [payoff, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    have a4 : payoff (g x) (fun u => if x = .inr 0 then δ * pt n x u else 0) =
        if x = .inr 0 then δ * payoff (g x) (pt n x) else 0 := by
      split_ifs
      · simp only [payoff, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      · simp [payoff]
    rw [← a1, ← a2, ← a3, ← a4]
    simp only [payoff, wt, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sum_congr rfl fun x _ => h x]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun x e => if tgt n e = x then payoff (g x) (pt n x) else 0),
    sum_comm (f := fun x e => if src n e = x then payoff (g x) (pt n (tgt n e)) else 0)]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_ite_eq']
  rw [Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, ite_true, Bool.false_eq_true, ite_false, sum_const_zero,
    add_zero, mul_sum]
  ring

/-- The total of the weights. -/
theorem sum_wt_total (n : ℕ) (δ : ℝ) : ∑ x, ∑ u, wt n δ x u = big n * (n + 3) - δ := by
  have h := sum_wt n δ fun _ _ => 1
  simp only [payoff, one_mul, pt_sum, sub_self, sum_const_zero, add_zero, mul_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  push_cast
  ring

theorem two_le_big (n : ℕ) : 2 ≤ big n := by
  have h1 := one_le_scale n
  have h2 : (2 : ℝ) ≤ Fintype.card (Edge n) := by
    have : 2 ≤ Fintype.card (Edge n) := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  unfold big
  nlinarith

theorem one_le_total (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1) : 1 ≤ ∑ x, ∑ u, wt n δ x u := by
  rw [sum_wt_total]
  have h1 := two_le_big n
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end TrustingExpert.Tower
