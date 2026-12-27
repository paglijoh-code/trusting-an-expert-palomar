/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Joint

@[expose] public section

/-!
# More cells

A frame with a question can be extended to one whose question has more cells, by giving the extra cells
no weight. Nothing that matters changes. The extra worlds are one for each cell of the new question, so
that every cell has a world in it.
-/

open Finset

namespace TrustingExpert.Cells

variable {Ω κ κ' : Type*} [Fintype Ω] [Fintype κ']

/-- The credence function on the larger set of worlds. -/
def cred (κ' : Type*) [Fintype κ'] (c : Credence Ω) : Credence (Ω ⊕ κ') where
  w := Sum.elim c.w fun _ => 0
  nonneg := by rintro (w | w); exacts [c.nonneg w, le_rfl]
  sum_one := by simp [c.sum_one]

/-- The question with more cells. -/
def quest (e : κ → κ') (q : Ω → κ) : Ω ⊕ κ' → κ' := Sum.elim (fun w => e (q w)) id

/-- The world of the old frame that stands for a world of the new one. -/
def back (κ' : Type*) (w₀ : Ω) : Ω ⊕ κ' → Ω := Sum.elim id fun _ => w₀

/-- The expert on the larger set of worlds. -/
def frame (κ' : Type*) [Fintype κ'] (P : Frame Ω) (w₀ : Ω) : Frame (Ω ⊕ κ') :=
  fun p => cred κ' (P (back κ' w₀ p))

omit [Fintype Ω] [Fintype κ'] in
theorem quest_surjective (e : κ → κ') (q : Ω → κ) : Function.Surjective (quest e q) :=
  fun u => ⟨.inr u, rfl⟩

theorem expect_cred (c : Credence Ω) (X : Ω ⊕ κ' → ℝ) :
    expect (cred κ' c) X = expect c fun w => X (.inl w) := by
  simp [expect, cred]

theorem marg_cred (e : κ → κ') (q : Ω → κ) (c : Credence Ω) (u : κ') [DecidableEq κ'] :
    marg (quest e q) (cred κ' c) u = ∑ w, if e (q w) = u then c.w w else 0 := by
  classical
  rw [marg, sum_filter, Fintype.sum_sum_type]
  have h : ∑ v : κ', (if quest e q (.inr v) = u then (cred κ' c).w (.inr v) else 0) = 0 :=
    sum_eq_zero fun v _ => by simp [cred]
  refine (add_eq_left.2 ?_).trans (sum_congr rfl fun w _ => ?_)
  · convert h
  · simp only [quest, cred, Sum.elim_inl]
    congr

theorem marg_cred_apply {e : κ → κ'} (he : Function.Injective e) (q : Ω → κ) (c : Credence Ω)
    (t : κ) : marg (quest e q) (cred κ' c) (e t) = marg q c t := by
  classical
  rw [marg_cred]
  simp only [he.eq_iff, marg, sum_filter]

theorem marg_cred_of_not_mem {e : κ → κ'} (q : Ω → κ) (c : Credence Ω) {u : κ'}
    (hu : ¬ ∃ t, e t = u) : marg (quest e q) (cred κ' c) u = 0 := by
  classical
  rw [marg_cred]
  exact sum_eq_zero fun w _ => ite_eq_right fun h => hu ⟨_, h⟩

theorem marg_cred_eq_iff {e : κ → κ'} (he : Function.Injective e) {q : Ω → κ} {c d : Credence Ω} :
    marg (quest e q) (cred κ' c) = marg (quest e q) (cred κ' d) ↔ marg q c = marg q d := by
  constructor
  · intro h
    funext t
    rw [← marg_cred_apply he, ← marg_cred_apply he, h]
  · intro h
    funext u
    by_cases hu : ∃ t, e t = u
    · obtain ⟨t, rfl⟩ := hu
      rw [marg_cred_apply he, marg_cred_apply he, h]
    · rw [marg_cred_of_not_mem q c hu, marg_cred_of_not_mem q d hu]

/-- Problems with at most `k` options are passed in the larger frame if they are in the smaller. -/
theorem valueQK {e : κ → κ'} (he : Function.Injective e) {k : ℕ} {q : Ω → κ} {π : Credence Ω}
    {P : Frame Ω} (h : ValueQK k q π P) (w₀ : Ω) :
    ValueQK k (quest e q) (cred κ' π) (frame κ' P w₀) := by
  intro n hn O S hO hS hR j
  rw [expect_cred, expect_cred]
  refine h n hn (fun i w => O i (.inl w)) (fun w => S (.inl w)) ?_ ?_ ?_ j
  · intro i v w hvw
    exact hO i (.inl v) (.inl w) (congrArg e hvw)
  · rw [dependsOnMarginal_iff] at hS ⊢
    exact fun v w hvw => hS (.inl v) (.inl w) ((marg_cred_eq_iff he).2 hvw)
  · intro w l
    have := hR (.inl w) l
    simp only [frame, back, Sum.elim_inl, id, expect_cred] at this
    exact this

/-- The same for the strategies that respect beliefs. -/
theorem valueQKBeliefs {e : κ → κ'} {k : ℕ} {q : Ω → κ} {π : Credence Ω}
    {P : Frame Ω} (h : ValueQKBeliefs k q π P) (w₀ : Ω) :
    ValueQKBeliefs k (quest e q) (cred κ' π) (frame κ' P w₀) := by
  intro n hn O S hO hS hR j
  rw [expect_cred, expect_cred]
  refine h n hn (fun i w => O i (.inl w)) (fun w => S (.inl w)) ?_ ?_ ?_ j
  · intro i v w hvw
    exact hO i (.inl v) (.inl w) (congrArg e hvw)
  · exact fun v w hvw => hS (.inl v) (.inl w) (congrArg (cred κ') hvw)
  · intro w l
    have := hR (.inl w) l
    simp only [frame, back, Sum.elim_inl, id, expect_cred] at this
    exact this

/-- An option about the old question, as one about the new. -/
noncomputable def opt (e : κ → κ') (o : κ → ℝ) : κ' → ℝ := Function.extend e o fun _ => 0

omit [Fintype κ'] in
theorem opt_mem {e : κ → κ'} (he : Function.Injective e) {o : κ → ℝ}
    (ho : ∀ t, 0 ≤ o t ∧ o t ≤ 1) (u : κ') : 0 ≤ opt e o u ∧ opt e o u ≤ 1 := by
  by_cases hu : ∃ t, e t = u
  · obtain ⟨t, rfl⟩ := hu
    rw [opt, he.extend_apply]
    exact ho t
  · rw [opt, Function.extend_apply' _ _ _ hu]
    exact ⟨le_rfl, zero_le_one⟩

theorem expect_opt {e : κ → κ'} (he : Function.Injective e) (q : Ω → κ) (c : Credence Ω)
    (o : κ → ℝ) : expect (cred κ' c) (fun p => opt e o (quest e q p)) =
      expect c fun w => o (q w) := by
  rw [expect_cred]
  simp only [quest, Sum.elim_inl, opt, he.extend_apply]

theorem strictlyRecommended {e : κ → κ'} (he : Function.Injective e) {q : Ω → κ} {P : Frame Ω}
    {n : ℕ} {o : Fin n → κ → ℝ} {S : Ω → Fin n}
    (h : StrictlyRecommended P (fun i w => o i (q w)) S) (w₀ : Ω) :
    StrictlyRecommended (frame κ' P w₀) (fun i p => opt e (o i) (quest e q p))
      fun p => S (back κ' w₀ p) := by
  intro p l hl
  simp only [frame, expect_opt he]
  exact h _ l hl

theorem expect_follow {e : κ → κ'} (he : Function.Injective e) (q : Ω → κ) (π : Credence Ω)
    {n : ℕ} (o : Fin n → κ → ℝ) (S : Ω → Fin n) (w₀ : Ω) :
    expect (cred κ' π) (follow (fun i p => opt e (o i) (quest e q p)) fun p => S (back κ' w₀ p)) =
      expect π (follow (fun i w => o i (q w)) S) := by
  rw [expect_cred]
  simp only [follow, back, quest, Sum.elim_inl, id, opt, he.extend_apply]
  rfl

/-- The expert has as many opinions as before. -/
theorem card_opinions {e : κ → κ'} (he : Function.Injective e) (q : Ω → κ) (π : Credence Ω)
    (P : Frame Ω) (w₀ : Ω) :
    (opinions (quest e q) (cred κ' π) (frame κ' P w₀)).card = (opinions q π P).card := by
  classical
  have h1 : opinions q π P =
      (opinions (quest e q) (cred κ' π) (frame κ' P w₀)).image fun y t => y (e t) := by
    ext x
    simp only [mem_image, mem_opinions]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨.inl w, hw, rfl⟩, funext fun t => marg_cred_apply he q (P w) t⟩
    · rintro ⟨y, ⟨w | w, hw, rfl⟩, rfl⟩
      · exact ⟨w, hw, funext fun t => (marg_cred_apply he q (P w) t).symm⟩
      · exact absurd hw (lt_irrefl _)
  rw [h1, card_image_of_injOn]
  intro x hx y hy hxy
  obtain ⟨v, -, rfl⟩ := mem_opinions.1 (mem_coe.1 hx)
  obtain ⟨w, -, rfl⟩ := mem_opinions.1 (mem_coe.1 hy)
  refine (marg_cred_eq_iff he).2 (funext fun t => ?_)
  have := congrFun hxy t
  simp only [frame, marg_cred_apply he] at this
  exact this

theorem marg_mem_opinions {e : κ → κ'} (he : Function.Injective e) {q : Ω → κ} {π : Credence Ω}
    {P : Frame Ω} {w₀ : Ω} (h : ∀ w, marg q (P w) ∈ opinions q π P) (p : Ω ⊕ κ') :
    marg (quest e q) (frame κ' P w₀ p) ∈ opinions (quest e q) (cred κ' π) (frame κ' P w₀) := by
  obtain ⟨w, hw, h1⟩ := mem_opinions.1 (h (back κ' w₀ p))
  exact mem_opinions.2 ⟨.inl w, hw, (marg_cred_eq_iff he).2 h1⟩

end TrustingExpert.Cells
