/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Joint
public import TrustingExpert.Farkas

@[expose] public section

/-!
# The theorem of Morris and Shin

S. Morris and H. S. Shin, "The rationality and efficacy of decisions under uncertainty and the value of
an experiment", Economic Theory 9 (1997), Theorem 3.1, for an expert and a question: marginal Value holds
if and only if the expert's opinions, together with the truth, form a process in which each opinion is the
average of what comes next.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- The weight `μ_x` of the worlds where the expert's opinion is `x`. -/
noncomputable def mass (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) : ℝ :=
  ∑ t, joint q π P x t

/-- The opinion `c_x` of `π` about the question, given that the expert's opinion is `x`. -/
noncomputable def truth (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (x : κ → ℝ) (t : κ) : ℝ :=
  joint q π P x t / mass q π P x

theorem mass_pos {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ} (hx : x ∈ opinions q π P) :
    0 < mass q π P x := sum_joint_pos_iff.2 hx

theorem mass_mul_truth {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {x : κ → ℝ}
    (hx : x ∈ opinions q π P) (t : κ) : mass q π P x * truth q π P x t = joint q π P x t :=
  mul_div_cancel₀ _ (mass_pos hx).ne'

/-- The process of Morris and Shin. It starts at the opinion `x` with probability `ν x`, moves from `x`
to `y` in proportion to `lam x y`, and stops at `x` in proportion to the weight of `x`. The equation says
that each opinion is the average of what comes next, whether another opinion or the truth. -/
def IsFlow (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) (ν : (κ → ℝ) → ℝ)
    (lam : (κ → ℝ) → (κ → ℝ) → ℝ) : Prop :=
  (∀ x ∈ opinions q π P, 0 ≤ ν x) ∧
  (∀ x ∈ opinions q π P, ∀ y ∈ opinions q π P, 0 ≤ lam x y) ∧
  ∀ x ∈ opinions q π P, ∀ t, (ν x + ∑ y ∈ opinions q π P, lam y x) * x t =
    mass q π P x * truth q π P x t + ∑ y ∈ opinions q π P, lam x y * y t

/-- The value of the `x`-th of a family of options at the point `y`, as a linear form. -/
def payoffForm {ι : Type*} (x : ι) (y : κ → ℝ) : (ι → κ → ℝ) →ₗ[ℝ] ℝ where
  toFun o := payoff (o x) y
  map_add' o o' := payoff_add (o x) (o' x) y
  map_smul' a o := payoff_mul a (o x) y

theorem payoff_single [DecidableEq κ] (t : κ) (y : κ → ℝ) : payoff (Pi.single t 1) y = y t := by
  simp [payoff, Pi.single_apply]

theorem payoff_zero (y : κ → ℝ) : payoff (fun _ => 0) y = 0 := by simp [payoff]

theorem valueQMarginal_of_flow {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) : ValueQMarginal q π P := by
  classical
  obtain ⟨hν, hl, hf⟩ := h
  refine valueQMarginal_iff_valueQK.2 fun k => valueQK_iff.2 fun n _ o s hs j => ?_
  set R := opinions q π P with hR
  let g : (κ → ℝ) → κ → ℝ := fun x t => o (s x) t - o j t
  have hg0 : ∀ x ∈ R, 0 ≤ payoff (g x) x := fun x hx => by
    rw [payoff_sub]; linarith [hs x hx j]
  have hg : ∀ x ∈ R, ∀ y ∈ R, payoff (g x) y ≤ payoff (g y) y := fun x _ y hy => by
    rw [payoff_sub, payoff_sub]; linarith [hs y hy (s x)]
  have e1 : ∀ x ∈ R, payoff (g x) (joint q π P x) =
      (ν x + ∑ y ∈ R, lam y x) * payoff (g x) x - ∑ y ∈ R, lam x y * payoff (g x) y := by
    intro x hx
    simp only [payoff, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have := hf x hx t
    rw [mass_mul_truth hx] at this
    have e : ∑ y ∈ R, lam x y * (g x t * y t) = g x t * ∑ y ∈ R, lam x y * y t := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    linear_combination (-(g x t)) * this
  have e2 : ∑ x ∈ R, ∑ y ∈ R, lam x y * payoff (g x) y ≤
      ∑ x ∈ R, ∑ y ∈ R, lam x y * payoff (g y) y :=
    sum_le_sum fun x hx => sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hg x hx y hy) (hl x hx y hy)
  have e3 : ∑ x ∈ R, ∑ y ∈ R, lam x y * payoff (g y) y =
      ∑ x ∈ R, (∑ y ∈ R, lam y x) * payoff (g x) x := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm
  have e4 : 0 ≤ ∑ x ∈ R, ν x * payoff (g x) x :=
    sum_nonneg fun x hx => mul_nonneg (hν x hx) (hg0 x hx)
  have e5 : ∑ x ∈ R, payoff (g x) (joint q π P x) =
      ∑ x ∈ R, payoff (o (s x)) (joint q π P x) - ∑ x ∈ R, payoff (o j) (joint q π P x) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => payoff_sub _ _ _
  rw [sum_congr rfl e1, sum_sub_distrib] at e5
  simp only [add_mul, sum_add_distrib] at e5
  linarith

theorem exists_flow_of_valueQMarginal {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQMarginal q π P) : ∃ ν lam, IsFlow q π P ν lam := by
  classical
  set R := opinions q π P with hR
  let f : (R × R) ⊕ R → ((R → κ → ℝ) →ₗ[ℝ] ℝ) := Sum.elim
    (fun p => payoffForm p.2 (p.2 : κ → ℝ) - payoffForm p.1 (p.2 : κ → ℝ))
    (fun x => payoffForm x (x : κ → ℝ))
  let g : (R → κ → ℝ) →ₗ[ℝ] ℝ := ∑ x : R, payoffForm x (joint q π P x)
  have hgv : ∀ o, g o = ∑ x : R, payoff (o x) (joint q π P x) := fun o => by
    simp only [g, LinearMap.sum_apply]; rfl
  obtain ⟨c, hc, hgc⟩ := farkas f g (by
    intro o ho
    let o' : Option R → κ → ℝ := fun i => i.elim (fun _ => 0) o
    let s : (κ → ℝ) → Option R := fun x => if hx : x ∈ R then some ⟨x, hx⟩ else none
    have hsx : ∀ x : R, s x = some x := fun x => by simp only [s, x.2, dite_true]
    have := (valueQMarginal_iff_valueQK.1 h _).apply le_rfl o' s (by
      intro x hx l
      rw [hsx ⟨x, hx⟩]
      have h2 : 0 ≤ payoff (o ⟨x, hx⟩) x := ho (.inr ⟨x, hx⟩)
      cases l with
      | none => simpa only [o', Option.elim, payoff_zero] using h2
      | some y =>
        have h1 : 0 ≤ payoff (o ⟨x, hx⟩) x - payoff (o y) x := ho (.inl (y, ⟨x, hx⟩))
        simpa only [o', Option.elim] using sub_nonneg.1 h1) none
    rw [hgv]
    have e : ∑ x ∈ R, payoff (o' (s x)) (joint q π P x) = ∑ x : R, payoff (o x) (joint q π P x) := by
      rw [← sum_coe_sort R]
      exact sum_congr rfl fun x _ => by rw [hsx]; rfl
    rw [← e]
    refine le_trans (le_of_eq ?_) this
    simp only [o', Option.elim, payoff_zero, sum_const_zero])
  refine ⟨fun x => if hx : x ∈ R then c (.inr ⟨x, hx⟩) else 0,
    fun x y => if hx : x ∈ R then if hy : y ∈ R then c (.inl (⟨x, hx⟩, ⟨y, hy⟩)) else 0 else 0,
    fun x hx => ?_, fun x hx y hy => ?_, fun x hx t => ?_⟩
  · have hx' : x ∈ R := hx
    simp only [hx', dite_true]; exact hc _
  · have hx' : x ∈ R := hx
    have hy' : y ∈ R := hy
    simp only [hx', hy', dite_true]; exact hc _
  · rw [mass_mul_truth hx, ← hR]
    have hx' : x ∈ R := hx
    have h1 := hgc (Pi.single ⟨x, hx⟩ (Pi.single t 1))
    have hp : ∀ (z : R) (y : κ → ℝ),
        payoff ((Pi.single (⟨x, hx⟩ : R) (Pi.single t 1) : R → κ → ℝ) z) y =
          if z = ⟨x, hx⟩ then y t else 0 := by
      intro z y
      by_cases hz : z = ⟨x, hx⟩
      · subst hz; simp [payoff_single]
      · rw [Pi.single_eq_of_ne hz, ite_eq_right hz]; exact payoff_zero y
    have hf1 : ∀ p : R × R, f (.inl p) (Pi.single ⟨x, hx⟩ (Pi.single t 1)) =
        (if p.2 = ⟨x, hx⟩ then (p.2 : κ → ℝ) t else 0) -
          if p.1 = ⟨x, hx⟩ then (p.2 : κ → ℝ) t else 0 := fun p => by
      rw [← hp p.2, ← hp p.1]; rfl
    have hf2 : ∀ z : R, f (.inr z) (Pi.single ⟨x, hx⟩ (Pi.single t 1)) =
        if z = ⟨x, hx⟩ then (z : κ → ℝ) t else 0 := fun z => by rw [← hp z]; rfl
    rw [hgv] at h1
    simp only [hp, Fintype.sum_sum_type, hf1, hf2, Fintype.sum_prod_type, mul_sub, mul_ite, mul_zero,
      sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at h1
    have h2 : ∑ a : R, ∑ b : R, (if a = ⟨x, hx⟩ then c (.inl (a, b)) * (b : κ → ℝ) t else 0) =
        ∑ b : R, c (.inl (⟨x, hx⟩, b)) * (b : κ → ℝ) t := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h2] at h1
    simp only [hx', dite_true]
    have e1 : ∑ y ∈ R, (if hy : y ∈ R then c (.inl (⟨y, hy⟩, ⟨x, hx⟩)) else 0) =
        ∑ a : R, c (.inl (a, ⟨x, hx⟩)) := by
      rw [← sum_coe_sort R]
      exact sum_congr rfl fun y _ => by simp only [y.2, dite_true]
    have e2 : ∑ y ∈ R, (if hy : y ∈ R then c (.inl (⟨x, hx⟩, ⟨y, hy⟩)) else 0) * y t =
        ∑ b : R, c (.inl (⟨x, hx⟩, b)) * (b : κ → ℝ) t := by
      rw [← sum_coe_sort R]
      exact sum_congr rfl fun y _ => by simp only [y.2, dite_true]
    rw [e1, e2, add_mul, sum_mul]
    linarith

/-- **Morris and Shin (1997), Theorem 3.1.** -/
theorem valueQMarginal_iff_flow {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∃ ν lam, IsFlow q π P ν lam :=
  ⟨exists_flow_of_valueQMarginal, fun ⟨_, _, h⟩ => valueQMarginal_of_flow h⟩

/-! ### The equation read as a process -/

/-- The expected number of visits to `x` is the weight of `x` plus what leaves it. -/
theorem IsFlow.visits {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) {x : κ → ℝ} (hx : x ∈ opinions q π P) :
    ν x + ∑ y ∈ opinions q π P, lam y x = mass q π P x + ∑ y ∈ opinions q π P, lam x y := by
  have h1 := sum_congr rfl fun t (_ : t ∈ univ) => h.2.2 x hx t
  simp only [mass_mul_truth hx, sum_add_distrib, ← mul_sum] at h1
  rw [opinions_sum hx, mul_one, sum_comm] at h1
  rw [h1, mass]
  congr 1
  exact sum_congr rfl fun y hy => by rw [← mul_sum, opinions_sum hy, mul_one]

/-- The average starting point is the average truth. -/
theorem IsFlow.start {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) (t : κ) :
    ∑ x ∈ opinions q π P, ν x * x t = marg q π t := by
  classical
  have h1 := sum_congr rfl fun x (hx : x ∈ opinions q π P) => h.2.2 x hx t
  rw [sum_add_distrib, sum_congr rfl fun x hx => mass_mul_truth hx t] at h1
  simp only [add_mul, sum_add_distrib, sum_mul] at h1
  rw [sum_comm (f := fun x y => lam y x * x t), add_left_inj] at h1
  rw [h1]
  have h2 := expect_eq_sum_joint q π P (Pi.single t 1)
  rw [expect_comp, payoff_single] at h2
  rw [h2]
  exact sum_congr rfl fun x _ => (payoff_single t _).symm

/-- The starting probabilities sum to one. -/
theorem IsFlow.sum_start {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} {ν : (κ → ℝ) → ℝ}
    {lam : (κ → ℝ) → (κ → ℝ) → ℝ} (h : IsFlow q π P ν lam) : ∑ x ∈ opinions q π P, ν x = 1 := by
  rw [← marg_sum q π, ← sum_congr rfl fun t _ => h.start t, sum_comm]
  exact sum_congr rfl fun x hx => by rw [← mul_sum, opinions_sum hx, mul_one]

end TrustingExpert
