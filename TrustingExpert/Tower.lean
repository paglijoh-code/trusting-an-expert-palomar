/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.TowerPoints
public import TrustingExpert.Counterexample

@[expose] public section

/-!
# No bounded number of options is enough

For every `k ≥ 2` an expert may pass every problem about a question with at most `k` options and fail
one with `k + 1`.
-/

open Finset

namespace TrustingExpert

namespace Tower

/-- If the options are best where they are chosen and the process gains nothing, then the chosen option
gains nothing at `r_1` either, unless there are more than `n + 2` options. -/
theorem tight (n : ℕ) {m : ℕ} (hm : m ≤ n + 2) (o : Fin m → Fin 3 → ℝ) (s : Pt n → Fin m)
    (hs : ∀ x l, payoff (o l) (pt n x) ≤ payoff (o (s x)) (pt n x)) (j : Fin m)
    (hB : ∑ x, payoff (fun u => o (s x) u - o j u) (wt n 0 x) ≤ 0) :
    payoff (fun u => o (s (.inr 0)) u - o j u) (pt n (.inr 0)) ≤ 0 := by
  let g : Pt n → Fin 3 → ℝ := fun x u => o (s x) u - o j u
  have hg0 : ∀ x, 0 ≤ payoff (g x) (pt n x) := fun x => by
    rw [payoff_sub]; linarith [hs x j]
  have hg : ∀ x y, payoff (g y) (pt n x) ≤ payoff (g x) (pt n x) := fun x y => by
    rw [payoff_sub, payoff_sub]; linarith [hs x (s y)]
  have h := sum_wt n 0 g
  have h1 : 0 ≤ ∑ i, payoff (g (.inl i)) (pt n (.inl i)) := sum_nonneg fun i _ => hg0 _
  have h2 : 0 ≤ ∑ e, (payoff (g (tgt n e)) (pt n (tgt n e)) -
      payoff (g (src n e)) (pt n (tgt n e))) := sum_nonneg fun e _ => sub_nonneg.2 (hg _ _)
  have hbig : 0 < big n := lt_of_lt_of_le two_pos (two_le_big n)
  have h3 : ∑ i, payoff (g (.inl i)) (pt n (.inl i)) = 0 := by
    refine le_antisymm ?_ h1
    by_contra hcon
    have := mul_pos hbig (not_le.1 hcon)
    linarith
  have h4 : ∑ e, (payoff (g (tgt n e)) (pt n (tgt n e)) -
      payoff (g (src n e)) (pt n (tgt n e))) = 0 := by
    rw [h3] at h
    linarith
  have hq : ∀ i, payoff (g (.inl i)) (pt n (.inl i)) = 0 := fun i =>
    (sum_eq_zero_iff_of_nonneg fun i _ => hg0 _).1 h3 i (mem_univ i)
  have he : ∀ e, payoff (g (src n e)) (pt n (tgt n e)) = payoff (g (tgt n e)) (pt n (tgt n e)) :=
    fun e => (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.2 (hg _ _)).1 h4 e
      (mem_univ e))).symm
  by_contra hcon
  rw [not_le] at hcon
  -- the chosen options as affine functions
  let b : Fin (n + 2) → ℝ := fun i => ct n (g (.inl i.succ))
  have e1 : ∀ i : Fin (n + 2), cs n (g (.inl i.succ)) = -(b i * (2 * sig n i + 2)) := by
    intro i
    have a1 := hq i.succ
    have a2 := (he (.inl i)).trans (hq i.castSucc)
    simp only [src, tgt, pt, Sum.elim_inl, payoff_emb, Fin.val_succ, Fin.val_castSucc] at a1 a2
    have a3 : sig n (i + 1) = sig n i + 2 := by unfold sig; push_cast; ring
    rw [a3] at a1
    simp only [b]
    linear_combination (1 / 2) * a1 - (1 / 2) * a2
  have e2 : ∀ i : Fin (n + 1), b i.castSucc = -payoff (g (.inr i)) (pt n (.inr i)) := by
    intro i
    have a1 := hq i.castSucc.succ
    have a2 := he (.inr (.inl i))
    simp only [src, tgt, Sum.elim_inl, Sum.elim_inr] at a2
    rw [← a2, ← Fin.succ_castSucc]
    simp only [pt, Sum.elim_inl, Sum.elim_inr, payoff_emb, Fin.val_succ, Fin.val_castSucc] at a1 ⊢
    simp only [b]
    linear_combination a1
  have e3 : ∀ i : Fin (n + 1), b i.succ = -payoff (g (.inr i)) (pt n (.inr i)) := by
    intro i
    have a1 := (he (.inl i.succ)).trans (hq i.succ.castSucc)
    have a2 := he (.inr (.inr i))
    simp only [src, tgt, Sum.elim_inl, Sum.elim_inr] at a1 a2
    rw [← a2]
    simp only [pt, Sum.elim_inl, Sum.elim_inr, payoff_emb, Fin.val_succ, Fin.val_castSucc] at a1 ⊢
    simp only [b]
    linear_combination a1
  have e4 : ∀ i, b i < 0 := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have := e2 0
      rw [Fin.castSucc_zero] at this
      rw [this]
      exact neg_lt_zero.2 hcon
    | succ i ih => rwa [e3 i, ← e2 i]
  -- so `n + 3` different options are in play
  let c : Option (Fin (n + 2)) → Fin m := fun i => i.elim j fun i => s (.inl i.succ)
  have hc : Function.Injective c := by
    have hne : ∀ i, s (.inl (Fin.succ i)) ≠ j := by
      intro i hi
      have : b i = 0 := by simp [b, ct, g, hi]
      exact (e4 i).ne this
    rintro (_ | i) (_ | i') h
    · rfl
    · exact absurd h.symm (hne i')
    · exact absurd h (hne i)
    · have hgg : g (.inl i.succ) = g (.inl i'.succ) := by
        funext u
        simp only [g]
        rw [show s (.inl i.succ) = s (.inl i'.succ) from h]
      have h5 := e1 i
      have h6 := e1 i'
      have h7 : b i = b i' := by simp only [b, hgg]
      rw [hgg, h6, h7, neg_inj] at h5
      have h8 := mul_left_cancel₀ (e4 i').ne h5
      have h9 : (i : ℝ) = i' := by unfold sig at h8; linarith
      exact congrArg some (Fin.ext (by exact_mod_cast h9))
  have := Fintype.card_le_of_injective c hc
  simp only [Fintype.card_option, Fintype.card_fin] at this
  omega

/-- For small `δ` every problem with at most `n + 2` options is passed. -/
theorem exists_delta (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ m ≤ n + 2, ∀ (o : Fin m → Fin 3 → ℝ)
    (s : Pt n → Fin m), (∀ x l, payoff (o l) (pt n x) ≤ payoff (o (s x)) (pt n x)) →
    ∀ j, ∑ x, payoff (o j) (wt n δ x) ≤ ∑ x, payoff (o (s x)) (wt n δ x) := by
  classical
  have hbd : ∀ p : (m : Fin (n + 3)) × (Pt n → Fin m) × Fin m, ∃ c : ℝ, 0 ≤ c ∧
      ∀ o : Fin p.1 → Fin 3 → ℝ,
        (∀ x l, payoff (o l) (pt n x) ≤ payoff (o (p.2.1 x)) (pt n x)) →
        payoff (fun u => o (p.2.1 (.inr 0)) u - o p.2.2 u) (pt n (.inr 0)) ≤
          c * ∑ x, payoff (fun u => o (p.2.1 x) u - o p.2.2 u) (wt n 0 x) := by
    rintro ⟨m, s, j⟩
    let f : Pt n × Fin m → ((Fin m → Fin 3 → ℝ) →ₗ[ℝ] ℝ) := fun p =>
      payoffForm (s p.1) (pt n p.1) - payoffForm p.2 (pt n p.1)
    let B : (Fin m → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      ∑ x, (payoffForm (s x) (wt n 0 x) - payoffForm j (wt n 0 x))
    let r : (Fin m → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      payoffForm (s (.inr 0)) (pt n (.inr 0)) - payoffForm j (pt n (.inr 0))
    have hB : ∀ o, B o = ∑ x, payoff (fun u => o (s x) u - o j u) (wt n 0 x) := fun o => by
      simp only [B, LinearMap.sum_apply, payoff_sub]; rfl
    have hr : ∀ o, r o = payoff (fun u => o (s (.inr 0)) u - o j u) (pt n (.inr 0)) := fun o => by
      rw [payoff_sub]; rfl
    have hf : ∀ o : Fin m → Fin 3 → ℝ, (∀ i, 0 ≤ f i o) ↔
        ∀ x l, payoff (o l) (pt n x) ≤ payoff (o (s x)) (pt n x) := fun o =>
      ⟨fun h x l => sub_nonneg.1 (h (x, l)), fun h p => sub_nonneg.2 (h p.1 p.2)⟩
    obtain ⟨c, hc, h⟩ := exists_le_mul_of_cone f B r fun o ho hb => by
      rw [hB] at hb
      rw [hr]
      exact tight n (by omega) o s ((hf o).1 ho) j hb
    refine ⟨c, hc, fun o ho => ?_⟩
    have := h o ((hf o).2 ho)
    rwa [hB, hr] at this
  choose c hc hle using hbd
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  have hC' : ∀ p, c p ≤ C := fun p => hC ⟨p, rfl⟩
  have hC0 : 0 ≤ C := (hc ⟨⟨1, by omega⟩, fun _ => ⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩).trans (hC' _)
  refine ⟨(C + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith), fun m hm o s hs j => ?_⟩
  have h1 := hle ⟨⟨m, by omega⟩, s, j⟩ o hs
  have h2 := hC' ⟨⟨m, by omega⟩, s, j⟩
  simp only at h1
  set c₀ := c ⟨⟨m, by omega⟩, s, j⟩
  set B := ∑ x, payoff (fun u => o (s x) u - o j u) (wt n 0 x) with hB
  have hB0 : 0 ≤ B := by
    rw [hB, sum_wt n 0 fun x u => o (s x) u - o j u]
    have a1 : 0 ≤ ∑ i, payoff (fun u => o (s (.inl i)) u - o j u) (pt n (.inl i)) :=
      sum_nonneg fun i _ => by rw [payoff_sub]; exact sub_nonneg.2 (hs _ _)
    have a2 : 0 ≤ ∑ e, (payoff (fun u => o (s (tgt n e)) u - o j u) (pt n (tgt n e)) -
        payoff (fun u => o (s (src n e)) u - o j u) (pt n (tgt n e))) :=
      sum_nonneg fun e _ => by
        rw [payoff_sub, payoff_sub]; linarith [hs (tgt n e) (s (src n e))]
    have a3 := mul_nonneg (le_trans zero_le_two (two_le_big n)) a1
    linarith
  have h3 : ∑ x, payoff (fun u => o (s x) u - o j u) (wt n (C + 1)⁻¹ x) =
      B - (C + 1)⁻¹ * payoff (fun u => o (s (.inr 0)) u - o j u) (pt n (.inr 0)) := by
    rw [hB, sum_wt n _ fun x u => o (s x) u - o j u, sum_wt n 0 fun x u => o (s x) u - o j u]
    ring
  have h4 : (C + 1)⁻¹ * payoff (fun u => o (s (.inr 0)) u - o j u) (pt n (.inr 0)) ≤ B := by
    rw [inv_mul_le_iff₀ (by linarith)]
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hB0
  simp only [payoff_sub, sum_sub_distrib] at h3
  simp only [payoff_sub] at h4
  linarith

/-! ### The problem with one more option -/

/-- The option `l_{i+1}`, with a small bonus that decreases in `i`. -/
noncomputable def line (n : ℕ) (ε : ℝ) (i : ℕ) : Fin 3 → ℝ :=
  opt n (2 * sig n i + 2) (-1) (-(sig n i * (sig n i + 2)) + ε * (n + 2 - i))

/-- Waiting, and the options `l_1, …, l_{n+2}`. -/
noncomputable def offer (n : ℕ) (ε : ℝ) : Fin (n + 3) → Fin 3 → ℝ :=
  Fin.cons (fun _ => 0) fun i : Fin (n + 2) => line n ε i

/-- The option followed at each opinion. -/
def pick (n : ℕ) : Pt n → Fin (n + 3) :=
  Sum.elim (Fin.cons 1 fun i => i.succ) fun i => i.castSucc.succ

theorem line_q (n : ℕ) (ε : ℝ) (i j : ℕ) : payoff (line n ε i) (emb n (sig n j) (sig n j ^ 2)) =
    -(4 * ((j : ℝ) - i) * (j - i - 1)) + ε * (n + 2 - i) := by
  rw [line, payoff_opt]
  unfold sig
  ring

theorem line_r (n : ℕ) (ε : ℝ) (i j : ℕ) :
    payoff (line n ε i) (emb n (sig n (j + 1)) (sig n (j + 1) ^ 2 - 1)) =
    1 - 4 * ((j : ℝ) + 1 - i) * (j - i) + ε * (n + 2 - i) := by
  rw [line, payoff_opt]
  unfold sig
  push_cast
  ring

private theorem gap {a b : ℕ} (h1 : a ≠ b) (h2 : a ≠ b + 1) : 2 ≤ ((a : ℝ) - b) * (a - b - 1) := by
  have h : (2 : ℤ) ≤ ((a : ℤ) - b) * (a - b - 1) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · have : (a : ℤ) - b ≤ -1 := by omega
      nlinarith
    · have : (2 : ℤ) ≤ (a : ℤ) - b := by omega
      nlinarith
  exact_mod_cast h

theorem pick_best (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε * (n + 2) < 1) (x : Pt n)
    (l : Fin (n + 3)) (hl : l ≠ pick n x) :
    payoff (offer n ε l) (pt n x) < payoff (offer n ε (pick n x)) (pt n x) := by
  have hbon : ∀ i : Fin (n + 2), ε ≤ ε * (n + 2 - (i : ℕ)) ∧ ε * (n + 2 - (i : ℕ)) < 1 := by
    intro i
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n + 2 := by exact_mod_cast i.2
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hcmp : ∀ i j : ℕ, i < j → ε * (n + 2 - (j : ℝ)) < ε * (n + 2 - (i : ℝ)) := by
    intro i j hij
    have : (i : ℝ) < j := by exact_mod_cast hij
    nlinarith
  have hzero : ∀ y : Fin 3 → ℝ, payoff (offer n ε 0) y = 0 := fun y => by simp [offer, payoff]
  have hsucc : ∀ i : Fin (n + 2), offer n ε i.succ = line n ε i := fun i => by simp [offer]
  rcases x with i | i
  · -- at `q_i` the chosen option is worth its bonus
    obtain ⟨p, hp, hpv⟩ : ∃ p : Fin (n + 2), pick n (.inl i) = p.succ ∧
        ((i : ℕ) = p ∧ (p : ℕ) = 0 ∨ (i : ℕ) = p + 1) := by
      refine Fin.cases ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩ (fun i => ⟨i, rfl, Or.inr (by simp)⟩) i
    rw [hp] at hl ⊢
    have hval : payoff (offer n ε p.succ) (pt n (.inl i)) = ε * (n + 2 - (p : ℕ)) := by
      rw [hsucc]
      simp only [pt, Sum.elim_inl, line_q]
      rcases hpv with ⟨h, -⟩ | h
      · rw [h]; ring
      · rw [h]; push_cast; ring
    rw [hval]
    refine Fin.cases (fun _ => ?_) (fun l hl => ?_) l hl
    · rw [hzero]; linarith [(hbon p).1]
    · have hlp : (l : ℕ) ≠ p := fun h => hl (congrArg _ (Fin.ext h))
      rw [hsucc]
      simp only [pt, Sum.elim_inl, line_q]
      by_cases h1 : (i : ℕ) = l
      · have := hcmp p l (by omega)
        rw [h1]
        linarith
      · have := gap h1 (show (i : ℕ) ≠ l + 1 by omega)
        linarith [(hbon p).1, (hbon l).2]
  · have hp : pick n (.inr i) = i.castSucc.succ := rfl
    rw [hp] at hl ⊢
    have hval : payoff (offer n ε i.castSucc.succ) (pt n (.inr i)) = 1 + ε * (n + 2 - (i : ℕ)) := by
      rw [hsucc]
      simp only [pt, Sum.elim_inr, Fin.val_castSucc, line_r]
      ring
    have hb := hbon i.castSucc
    rw [Fin.val_castSucc] at hb
    rw [hval]
    refine Fin.cases (fun _ => ?_) (fun l hl => ?_) l hl
    · rw [hzero]; linarith
    · have hli : (l : ℕ) ≠ i := fun h => hl (congrArg _ (Fin.ext h))
      rw [hsucc]
      simp only [pt, Sum.elim_inr, line_r]
      by_cases h1 : (l : ℕ) = i + 1
      · have := hcmp i l (by omega)
        rw [h1] at this ⊢
        push_cast at this ⊢
        linarith
      · have := gap (a := i + 1) (b := l) (by omega) (by omega)
        push_cast at this
        have e : ((i : ℕ) : ℝ) + 1 - (l : ℕ) - 1 = (i : ℕ) - (l : ℕ) := by ring
        rw [e] at this
        linarith [hb.1, (hbon l).2]

/-- Following is worth less than waiting. -/
theorem pick_bad (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ1 : δ ≤ 1)
    (h : ε * (n + 2) * (∑ x, ∑ u, wt n δ x u) < δ) :
    ∑ x, payoff (offer n ε (pick n x)) (wt n δ x) < 0 := by
  -- without the bonuses the sum is `-δ`
  have hsucc : ∀ (ε : ℝ) (i : Fin (n + 2)), offer n ε i.succ = line n ε i := fun ε i => by
    simp [offer]
  have h0 : ∑ x, payoff (offer n 0 (pick n x)) (wt n δ x) = -δ := by
    rw [sum_wt n δ fun x => offer n 0 (pick n x)]
    have a1 : ∀ i, payoff (offer n 0 (pick n (.inl i))) (pt n (.inl i)) = 0 := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · have : pick n (.inl 0) = Fin.succ 0 := rfl
        rw [this, hsucc]
        simp only [pt, Sum.elim_inl, line_q]
        simp
      · have : pick n (.inl i.succ) = i.succ := rfl
        rw [this, hsucc]
        simp only [pt, Sum.elim_inl, line_q, Fin.val_succ]
        push_cast; ring
    have a2 : ∀ i, payoff (offer n 0 (pick n (.inr i))) (pt n (.inr i)) = 1 := by
      intro i
      have : pick n (.inr i) = i.castSucc.succ := rfl
      rw [this, hsucc]
      simp only [pt, Sum.elim_inr, line_r, Fin.val_castSucc]
      ring
    have a3 : ∀ e, payoff (offer n 0 (pick n (tgt n e))) (pt n (tgt n e)) -
        payoff (offer n 0 (pick n (src n e))) (pt n (tgt n e)) = 0 := by
      rintro (i | i | i)
      · have h1 : pick n (src n (.inl i)) = i.succ := rfl
        have h2 : tgt n (.inl i) = .inl i.castSucc := rfl
        rw [h1, h2, a1, hsucc]
        simp only [pt, Sum.elim_inl, line_q, Fin.val_castSucc]
        ring
      · have h1 : pick n (src n (.inr (.inl i))) = i.castSucc.succ := rfl
        have h2 : tgt n (.inr (.inl i)) = .inr i := rfl
        rw [h1, h2, a2, hsucc]
        simp only [pt, Sum.elim_inr, line_r, Fin.val_castSucc]
        ring
      · have h1 : pick n (src n (.inr (.inr i))) = i.succ.succ := rfl
        have h2 : tgt n (.inr (.inr i)) = .inr i := rfl
        rw [h1, h2, a2, hsucc]
        simp only [pt, Sum.elim_inr, line_r, Fin.val_succ]
        push_cast; ring
    simp only [a1, a2, a3, sum_const_zero]
    ring
  -- the bonuses add little
  have hle : ∀ x, payoff (offer n ε (pick n x)) (wt n δ x) ≤
      payoff (offer n 0 (pick n x)) (wt n δ x) + ε * (n + 2) * ∑ u, wt n δ x u := by
    intro x
    unfold payoff
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg n hδ1 x u)
    have hn : (0 : ℝ) ≤ ε * (n + 2) := by positivity
    refine Fin.cases ?_ (fun i => ?_) (pick n x)
    · simp only [offer, Fin.cons_zero]; linarith
    · rw [hsucc, hsucc]
      have hi : (0 : ℝ) ≤ ε * (i : ℕ) := by positivity
      fin_cases u <;> simp [line, opt] <;> linarith
  calc ∑ x, payoff (offer n ε (pick n x)) (wt n δ x)
      ≤ ∑ x, (payoff (offer n 0 (pick n x)) (wt n δ x) + ε * (n + 2) * ∑ u, wt n δ x u) :=
        sum_le_sum fun x _ => hle x
    _ = -δ + ε * (n + 2) * ∑ x, ∑ u, wt n δ x u := by rw [sum_add_distrib, h0, mul_sum]
    _ < 0 := by linarith

end Tower

/-- The case of one option: three worlds, the prior certain of the first, the expert always certain of the
second. -/
theorem exists_tower_one :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin 3) (π : Credence Ω) (P : Frame Ω)
      (O : Fin (1 + 1) → Ω → ℝ) (S : Ω → Fin (1 + 1)) (j : Fin (1 + 1)),
      Function.Surjective q ∧ Introspective P ∧ (2 ≤ 1 → (opinions q π P).card = 2 * 1) ∧
      (∀ w, marg q (P w) ∈ opinions q π P) ∧ ValueQKBeliefs 1 q π P ∧
      (∀ i, QMeasurable q (O i)) ∧
      StrictlyRecommended P O S ∧ (∀ T, Recommended P O T ↔ T = S) ∧
      expect π (follow O S) < expect π (O j) := by
  let c : Fin 3 → Credence (Fin 3) := fun i =>
    { w := fun v => if v = i then 1 else 0
      nonneg := fun v => by split_ifs <;> norm_num
      sum_one := by simp }
  have hc : ∀ i X, expect (c i) X = X i := fun i X => by simp [expect, c]
  let O : Fin (1 + 1) → Fin 3 → ℝ := ![fun _ => 0, ![-1, 1, 0]]
  have hs : StrictlyRecommended (fun _ : Fin 3 => c 1) O fun _ => 1 := by
    intro w l hl
    have h0 : l = 0 := (Fin.exists_fin_two.1 ⟨l, rfl⟩).elim id fun h => absurd h hl
    rw [h0, hc, hc]
    simp [O]
  refine ⟨Fin 3, inferInstance, id, c 0, fun _ => c 1, O, fun _ => 1, 0, Function.surjective_id,
    fun _ _ _ => rfl, fun h => absurd h (by norm_num),
    fun w => mem_opinions.2 ⟨0, by simp [c], rfl⟩, ?_, fun i v w h => congrArg (O i) h, hs,
    fun T => ⟨fun h => hs.eq_of_recommended h, ?_⟩, ?_⟩
  · intro n hn O S _ _ _ j
    have h1 : ∀ w, S w = j := fun w => Fin.ext (by omega)
    have h2 : follow O S = O j := funext fun w => by simp only [follow, h1]
    rw [h2]
  · rintro rfl w l
    by_cases h : l = 1
    · rw [h]
    · exact (hs w l h).le
  · rw [hc, hc]
    simp [follow, O]

/-- **No bounded number of options is enough.** For every `k ≥ 1` there is a frame with a question with
three cells, in which the expert has `2k` opinions about the question if `k ≥ 2`, all at worlds of positive
weight, such that every problem with at most `k` options is passed, by every strategy that respects
beliefs, and in some problem with `k + 1` options the only recommended strategy is worth less than one of
the options. -/
theorem exists_tower {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin 3) (π : Credence Ω) (P : Frame Ω)
      (O : Fin (k + 1) → Ω → ℝ) (S : Ω → Fin (k + 1)) (j : Fin (k + 1)),
      Function.Surjective q ∧ Introspective P ∧ (2 ≤ k → (opinions q π P).card = 2 * k) ∧
      (∀ w, marg q (P w) ∈ opinions q π P) ∧ ValueQKBeliefs k q π P ∧
      (∀ i, QMeasurable q (O i)) ∧
      StrictlyRecommended P O S ∧ (∀ T, Recommended P O T ↔ T = S) ∧
      expect π (follow O S) < expect π (O j) := by
  classical
  rcases hk.eq_or_lt with rfl | hk
  · exact exists_tower_one
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨δ, hδ, hδ1, hV⟩ := Tower.exists_delta n
  set W := ∑ x, ∑ u, Tower.wt n δ x u with hW
  have hW1 : 1 ≤ W := Tower.one_le_total n hδ1
  have hW0 : 0 < W := by linarith
  let v : Tower.Pt n → Fin 3 → ℝ := fun x u => W⁻¹ * Tower.wt n δ x u
  have g0 : ∀ x u, 0 ≤ v x u := fun x u =>
    mul_nonneg (inv_nonneg.2 hW0.le) (Tower.wt_nonneg n hδ1 x u)
  have g1 : ∑ x, ∑ u, v x u = 1 := by
    simp only [v, ← mul_sum]
    rw [← hW, inv_mul_cancel₀ hW0.ne']
  have hp : ∀ (o : Fin 3 → ℝ) x, payoff o (v x) = W⁻¹ * payoff o (Tower.wt n δ x) := fun o x => by
    simp only [payoff, v, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  let ε := δ / (2 * (n + 2) * W)
  have hn : (0 : ℝ) < n + 2 := by positivity
  have hε : 0 < ε := by positivity
  have hεW : ε * (n + 2) * W = δ / 2 := by simp only [ε]; field_simp
  have hε1 : ε * (n + 2) < 1 := by
    have : ε * (n + 2) ≤ ε * (n + 2) * W := le_mul_of_one_le_right (by positivity) hW1
    linarith
  have h0 : ∀ x u, 0 ≤ Tower.pt n x u := fun x u => (Tower.pt_pos n x u).le
  let P : Frame (Fin 3 × Tower.Pt n) := dataFrame (Tower.pt n) h0 (Tower.pt_sum n)
  let π : Credence (Fin 3 × Tower.Pt n) := dataPrior v g0 g1
  have hE : ∀ (o : Fin 3 → ℝ) p, expect (P p) (fun w => o w.1) = payoff o (Tower.pt n p.2) :=
    fun o p => expect_dataFrame o p
  have hm : ∀ p, marg Prod.fst (P p) = Tower.pt n p.2 := by
    intro p
    funext t
    have h1 := hE (Pi.single t 1) p
    rwa [expect_comp Prod.fst (P p) (Pi.single t 1), payoff_single, payoff_single] at h1
  have hstrict : StrictlyRecommended P (fun i w => Tower.offer n ε i w.1)
      fun w => Tower.pick n w.2 := by
    intro w l hl
    rw [hE, hE]
    exact Tower.pick_best n hε hε1 w.2 l hl
  -- each opinion has positive weight
  have hpos : ∀ x, ∃ u, 0 < v x u := by
    intro x
    by_contra hcon
    push Not at hcon
    have hz : ∀ u, Tower.wt n δ x u = 0 := fun u => by
      have h1 := le_antisymm (hcon u) (g0 x u)
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hW0.ne')
    -- otherwise the option that pays `1` at `x` only would be worth nothing
    have h1 := Tower.sum_wt n δ fun y _ => if y = x then 1 else 0
    have hl : ∑ y, payoff (fun _ => if y = x then 1 else 0) (Tower.wt n δ y) = 0 := by
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : y = x
      · subst hy; simp [payoff, hz]
      · simp [payoff, hy]
    have hc : ∀ (c : ℝ) y, payoff (fun _ => c) (Tower.pt n y) = c := fun c y => by
      simp only [payoff, ← mul_sum, Tower.pt_sum, mul_one]
    rw [hl] at h1
    simp only [hc, sum_sub_distrib] at h1
    have hcard : ∑ e, (if Tower.src n e = x then (1 : ℝ) else 0) ≤ Fintype.card (Tower.Edge n) := by
      refine (sum_le_card_nsmul univ _ 1 fun e _ => ?_).trans (by simp)
      split_ifs <;> norm_num
    have htgt : ∀ e, (0 : ℝ) ≤ if Tower.tgt n e = x then 1 else 0 := fun e => by split_ifs <;> norm_num
    have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hbig : (Fintype.card (Tower.Edge n) : ℝ) + 1 < Tower.big n := by
      have h7 : (4 : ℝ) ≤ Fintype.card (Tower.Edge n) := by
        have : 4 ≤ Fintype.card (Tower.Edge n) := by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        exact_mod_cast this
      have h9 : (8 : ℝ) ≤ Tower.scale n := by unfold Tower.scale; nlinarith
      unfold Tower.big
      nlinarith
    rcases x with i | i
    · have h2 : ∑ l, (if (Sum.inl l : Tower.Pt n) = .inl i then (1 : ℝ) else 0) = 1 := by simp
      have h3 := sum_nonneg fun e (_ : e ∈ univ) => htgt e
      rw [h2] at h1
      simp only [reduceCtorEq, ite_false] at h1
      linarith
    · have h2 : ∑ l, (if (Sum.inl l : Tower.Pt n) = .inr i then (1 : ℝ) else 0) = 0 := by simp
      have h3 : ∑ e, (if Tower.src n e = .inr i then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun e _ => by rcases e with e | e | e <;> simp [Tower.src]
      have h4 : (2 : ℝ) ≤ ∑ e, if Tower.tgt n e = .inr i then (1 : ℝ) else 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [Tower.tgt]
        norm_num
      have h5 : δ * (if (Sum.inr 0 : Tower.Pt n) = .inr i then (1 : ℝ) else 0) ≤ δ := by
        split_ifs <;> linarith
      rw [h2, h3] at h1
      linarith
  have hop : opinions Prod.fst π P = univ.image (Tower.pt n) := by
    ext x
    rw [mem_opinions]
    simp only [mem_image, mem_univ, true_and, hm]
    constructor
    · rintro ⟨w, -, h⟩
      exact ⟨w.2, h⟩
    · rintro ⟨y, h⟩
      obtain ⟨u, hu⟩ := hpos y
      exact ⟨(u, y), hu, h⟩
  refine ⟨Fin 3 × Tower.Pt n, inferInstance, Prod.fst, π, P, fun i w => Tower.offer n ε i w.1,
    fun w => Tower.pick n w.2, 0, fun t => ⟨(t, .inl 0), rfl⟩, ?_, ?_, ?_, ?_, ?_, hstrict, ?_, ?_⟩
  · intro a b h
    have h2 : a.2 = b.2 := by
      by_contra hne
      simp [P, dataFrame, hne] at h
    simp only [P, dataFrame, h2]
  · intro _
    rw [hop, card_image_of_injective _ (Tower.pt_injective n), card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    ring
  · intro w
    rw [hop, hm]
    exact mem_image_of_mem _ (mem_univ _)
  · refine valueQKBeliefs_data fun m hm' o s hs j => ?_
    simp only [hp, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hV m hm' o s hs j) (inv_nonneg.2 hW0.le)
  · exact fun i => qMeasurable_comp Prod.fst (Tower.offer n ε i)
  · intro T
    refine ⟨fun h => hstrict.eq_of_recommended h, ?_⟩
    rintro rfl w l
    by_cases hl : l = Tower.pick n w.2
    · rw [hl]
    · exact (hstrict w l hl).le
  · have e1 : expect π (follow (fun i w => Tower.offer n ε i w.1) fun w => Tower.pick n w.2) =
        ∑ x, payoff (Tower.offer n ε (Tower.pick n x)) (v x) :=
      expect_dataPrior fun x => Tower.offer n ε (Tower.pick n x)
    have e2 : expect π (fun w => Tower.offer n ε 0 w.1) = 0 := by
      simp [expect, Tower.offer]
    rw [e1, e2]
    simp only [hp, ← mul_sum]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hW0)
      (Tower.pick_bad n hε hδ1 (by rw [← hW, hεW]; linarith))

/-- Passing every problem with at most `k` options does not secure passing those with `k + 1`. -/
theorem exists_valueQK_not_succ {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin 3) (π : Credence Ω) (P : Frame Ω),
      ValueQK k q π P ∧ ¬ ValueQK (k + 1) q π P := by
  obtain ⟨Ω, _, q, π, P, O, S, j, -, -, -, -, hV, hO, hS, hT, hlt⟩ := exists_tower hk
  refine ⟨Ω, _, q, π, P, hV.valueQK, fun h => ?_⟩
  exact absurd (h (k + 1) le_rfl O S hO (hS.dependsOnMarginal hO) ((hT S).2 rfl) j) (not_le.2 hlt)

end TrustingExpert
