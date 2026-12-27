/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.QRelative

@[expose] public section

/-!
# What suffices for Value about a question

Total Trust about a question does not give Value about it (`QRelative.conjecture_fails`). Here is what does.

* `follow_ge`: if Total Trust w.r.t. `Q` holds, the payoff of following is `Q`-measurable and the
  strategy depends only on the expert's `Q`-marginal, then `π` expects following to do at least
  as well as every option.
* `valueQMarginal_of_totalTrustQ_qPlus`: Total Trust w.r.t. `Q⁺` gives Value w.r.t. `Q` for
  strategies that depend only on the expert's `Q`-marginal. `Q⁺` refines `Q` by that marginal.
* `value_of_totalTrust`: the finest case, Total Trust implies Value (Dorst et al. 2021,
  Theorem 2.2, left to right), by a different proof.
* `valueQMarginal_of_collinear`, `valueQMarginal_of_two_cells`: if the expert's `Q`-marginals lie
  on a line, as they must for a two-cell `Q`, Total Trust w.r.t. `Q` is enough. For two cells, the
  tie-free case is the V-shaped decomposition of Kleinberg, Paes Leme, Schneider and Teng
  ("U-calibration", 2023, Theorem 8).
-/

open Finset Filter Topology

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

theorem expect_sub (c : Credence Ω) (X Y : Ω → ℝ) :
    expect c (fun w => X w - Y w) = expect c X - expect c Y := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_lin (c : Credence Ω) (a b : ℝ) (X Y : Ω → ℝ) :
    expect c (fun w => a * X w + b * Y w) = a * expect c X + b * expect c Y := by
  simp only [expect, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem expect_affine (c : Credence Ω) (a b : ℝ) (Y : Ω → ℝ) :
    expect c (fun w => b + a * Y w) = b + a * expect c Y := by
  have h : expect c (fun _ => b) = b := by
    simp only [expect, ← sum_mul, c.sum_one, one_mul]
  have h2 : expect c (fun w => b + a * Y w) = expect c (fun _ => b) + a * expect c Y := by
    simp only [expect, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [h2, h]

theorem expect_eq_of_marginal {q : Ω → κ} {c d : Credence Ω} {X : Ω → ℝ} (hX : QMeasurable q X)
    (h : ∀ u, cellCred q c u = cellCred q d u) : expect c X = expect d X := by
  classical
  have key : ∀ e : Credence Ω, expect e X =
      ∑ k ∈ univ.image q, ∑ ω ∈ univ.filter (fun ω => q ω = k), e.w ω * X ω := by
    intro e
    exact (sum_fiberwise_of_maps_to (fun ω _ => mem_image_of_mem q (mem_univ ω)) _).symm
  rw [key, key]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨u, -, rfl⟩ := mem_image.1 hk
  have h1 : ∀ e : Credence Ω, ∑ ω ∈ univ.filter (fun ω => q ω = q u), e.w ω * X ω =
      cellCred q e u * X u := by
    intro e
    unfold cellCred
    rw [sum_mul]
    refine sum_congr (by ext; simp) fun ω hω => ?_
    rw [hX ω u (by simpa using hω)]
  rw [h1, h1, h u]

theorem cellCred_eq_expect (q : Ω → κ) (c : Credence Ω) (u : Ω) [DecidableEq κ] :
    cellCred q c u = expect c (fun v => if q v = q u then 1 else 0) := by
  unfold cellCred expect
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : q v = q u <;> simp [h]

/-- Total Trust in summed form. Only worlds of positive `π`-weight matter for the set. -/
theorem tt_sum {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : TotalTrustQ q π P) {X : Ω → ℝ}
    (hX : QMeasurable q X) (t : ℝ) (A : Finset Ω)
    (hA : ∀ w, 0 < π.w w → (w ∈ A ↔ t ≤ expect (P w) X)) :
    t * π.pr A ≤ ∑ w ∈ A, π.w w * X w := by
  classical
  have hs : ∀ f : Ω → ℝ,
      ∑ w ∈ A, π.w w * f w = ∑ w ∈ expectAtLeast P X t, π.w w * f w := by
    intro f
    have e : ∀ B : Finset Ω, ∑ w ∈ B, π.w w * f w = ∑ w, if w ∈ B then π.w w * f w else 0 := by
      intro B
      rw [sum_ite_mem, univ_inter]
    rw [e A, e (expectAtLeast P X t)]
    refine sum_congr rfl fun w _ => ?_
    rcases (π.nonneg w).eq_or_lt with h0 | h0
    · simp [← h0]
    · have e2 : w ∈ A ↔ w ∈ expectAtLeast P X t := by
        rw [hA w h0]; simp [expectAtLeast]
      simp only [e2]
  have hp : π.pr A = π.pr (expectAtLeast P X t) := by
    have := hs (fun _ => 1)
    simpa [Credence.pr] using this
  rw [hs X, hp]
  have hnn : 0 ≤ π.pr (expectAtLeast P X t) := sum_nonneg fun w _ => π.nonneg w
  rcases hnn.eq_or_lt with h0 | h0
  · have hz : ∀ w ∈ expectAtLeast P X t, π.w w = 0 :=
      (sum_eq_zero_iff_of_nonneg fun w _ => π.nonneg w).1 h0.symm
    rw [← h0, mul_zero, sum_eq_zero fun w hw => by rw [hz w hw, zero_mul]]
  · have := h X hX t h0
    unfold condExpect at this
    exact (le_div_iff₀ h0).1 this

private theorem small (c d : ℝ) (hd : 0 < d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < d := by
  have h : Tendsto (fun ε : ℝ => ε * c) (𝓝 0) (𝓝 (0 * c)) :=
    (continuous_id.mul continuous_const).tendsto 0
  have h' : Tendsto (fun ε : ℝ => ε * c) (𝓝[>] 0) (𝓝 (0 * c)) := h.mono_left nhdsWithin_le_nhds
  exact h'.eventually_lt_const (by simpa using hd)

/-- If Total Trust w.r.t. `q` holds, the options and the payoff of following are `q`-measurable,
and the recommended strategy depends only on the expert's `q`-marginal, then `π` expects
following to do at least as well as any option. -/
theorem follow_ge {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (hTT : TotalTrustQ q π P) {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (hF : QMeasurable q (follow O S)) (hS : DependsOnMarginal q P S) (hrec : Recommended P O S)
    (j : Fin n) : expect π (O j) ≤ expect π (follow O S) := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set W : Finset Ω := univ.filter (fun w => 0 < π.w w) with hWdef
  have memW : ∀ w, w ∈ W ↔ 0 < π.w w := fun w => by simp [hWdef]
  let L : Fin n → Ω → ℝ := fun i w => follow O S w - O i w
  have hL : ∀ i, QMeasurable q (L i) := fun i v w h => by
    simp only [L]; rw [hF v w h, hO i v w h]
  -- some positive world expects following to do worse than `O j`
  have hneg : ∃ w ∈ W, expect (P w) (L j) < 0 := by
    by_contra h
    push Not at h
    have h1 := tt_sum hTT (hL j) 0 W
      (fun w hw => ⟨fun hw' => h w hw', fun _ => (memW w).2 hw⟩)
    have e : ∑ w ∈ W, π.w w * L j w = expect π (L j) := by
      refine sum_subset (subset_univ _) fun w _ hw => ?_
      have : π.w w = 0 := le_antisymm (not_lt.1 fun h' => hw ((memW w).2 h')) (π.nonneg w)
      rw [this, zero_mul]
    rw [e, expect_sub, zero_mul] at h1
    linarith
  obtain ⟨w₀, hw₀, hlt⟩ := hneg
  obtain ⟨⟨a, i⟩, hai, hmin⟩ := exists_min_image (W ×ˢ (univ : Finset (Fin n)))
    (fun p => expect (P p.1) (L p.2)) ⟨(w₀, j), by simp [hw₀]⟩
  obtain ⟨m, hm⟩ : ∃ m, expect (P a) (L i) = m := ⟨_, rfl⟩
  have hmin' : ∀ w ∈ W, ∀ l, m ≤ expect (P w) (L l) := fun w hw l => by
    have := hmin (w, l) (by simp [hw])
    simpa [hm] using this
  have hm0 : m < 0 := lt_of_le_of_lt (hmin' w₀ hw₀ j) hlt
  have haW : a ∈ W := by simpa using (mem_product.1 hai).1
  -- among worlds attaining the minimum, one whose marginal has maximal norm
  let N : Credence Ω → Credence Ω → ℝ := fun c d => ∑ u, cellCred q c u * cellCred q d u
  set T : Finset Ω := W.filter (fun w => ∃ l, expect (P w) (L l) = m) with hT
  obtain ⟨τ, hτT, hmax⟩ := exists_max_image T (fun w => N (P w) (P w))
    ⟨a, by simp only [hT, mem_filter]; exact ⟨haW, i, hm⟩⟩
  obtain ⟨hτW, l, hl⟩ : τ ∈ W ∧ ∃ l, expect (P τ) (L l) = m := by
    simpa only [hT, mem_filter] using hτT
  have hτpos := (memW τ).1 hτW
  obtain ⟨k, hk⟩ : ∃ k, S τ = k := ⟨_, rfl⟩
  have hkm : expect (P τ) (L k) = m := by
    refine le_antisymm ?_ (hmin' τ hτW k)
    have h1 := hrec τ l
    rw [hk] at h1
    have e1 : expect (P τ) (L k) = expect (P τ) (follow O S) - expect (P τ) (O k) :=
      expect_sub _ _ _
    have e2 : expect (P τ) (L l) = expect (P τ) (follow O S) - expect (P τ) (O l) :=
      expect_sub _ _ _
    linarith
  -- the quantity whose expectation is the dot product with `τ`'s marginal
  let Y : Ω → ℝ := fun v => ∑ u, if q v = q u then cellCred q (P τ) u else 0
  have hY : QMeasurable q Y := fun v w h => by simp only [Y, h]
  have hYE : ∀ c : Credence Ω, expect c Y = N c (P τ) := by
    intro c
    simp only [expect, Y, N, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    generalize cellCred q (P τ) u = x
    unfold cellCred
    rw [sum_mul, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : q v = q u <;> simp [h]
  set A : Finset Ω := W.filter (fun w => ∀ u, cellCred q (P w) u = cellCred q (P τ) u) with hA
  have memA : ∀ w, w ∈ A ↔ w ∈ W ∧ ∀ u, cellCred q (P w) u = cellCred q (P τ) u := fun w => by
    simp only [hA, mem_filter]
  have hτA : τ ∈ A := (memA τ).2 ⟨hτW, fun _ => rfl⟩
  have strict : ∀ w ∈ W, w ∉ A → expect (P w) (L k) = m → N (P w) (P τ) < N (P τ) (P τ) := by
    intro w hw hwA hwm
    have hwT : w ∈ T := by simp only [hT, mem_filter]; exact ⟨hw, k, hwm⟩
    have h1 := hmax w hwT
    have h2 : ∃ u, cellCred q (P w) u ≠ cellCred q (P τ) u := by
      by_contra h
      push Not at h
      exact hwA ((memA w).2 ⟨hw, h⟩)
    obtain ⟨u, hu⟩ := h2
    have h3 : 0 < ∑ u, (cellCred q (P w) u - cellCred q (P τ) u) ^ 2 :=
      sum_pos' (fun _ _ => sq_nonneg _) ⟨u, mem_univ u, by have := sub_ne_zero.2 hu; positivity⟩
    have h4 : ∑ u, (cellCred q (P w) u - cellCred q (P τ) u) ^ 2 =
        N (P w) (P w) - 2 * N (P w) (P τ) + N (P τ) (P τ) := by
      simp only [N, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith
  have hLA : ∀ w ∈ A, L k w = 0 := by
    intro w hw
    have : S w = k := by rw [← hk]; exact hS w τ ((memA w).1 hw).2
    simp only [L, follow, this, sub_self]
  have hprA : 0 < π.pr A := sum_pos' (fun w _ => π.nonneg w) ⟨τ, hτA, hτpos⟩
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ W, w ∉ A →
      -1 * expect (P w) (L k) + ε * N (P w) (P τ) < -1 * m + ε * N (P τ) (P τ) := by
    rw [Filter.eventually_all_finset W]
    intro w hw
    by_cases hwm : expect (P w) (L k) = m
    · filter_upwards [self_mem_nhdsWithin] with ε hε hwA
      have := mul_lt_mul_of_pos_left (strict w hw hwA hwm) (Set.mem_Ioi.1 hε)
      rw [hwm]; linarith
    · have hgt : m < expect (P w) (L k) := lt_of_le_of_ne (hmin' w hw k) (Ne.symm hwm)
      filter_upwards [small (N (P w) (P τ) - N (P τ) (P τ)) (expect (P w) (L k) - m)
        (by linarith)] with ε hε _
      rw [mul_sub] at hε
      linarith
  have ev2 := small ((∑ w ∈ A, π.w w * Y w) - π.pr A * N (P τ) (P τ)) (-m * π.pr A)
    (mul_pos (by linarith) hprA)
  obtain ⟨ε, h1, h2⟩ := (ev1.and ev2).exists
  have eX : ∀ c : Credence Ω, expect c (fun v => -1 * L k v + ε * Y v) =
      -1 * expect c (L k) + ε * N c (P τ) := fun c => by rw [expect_lin, hYE]
  have hXm : QMeasurable q (fun v => -1 * L k v + ε * Y v) := fun v w h => by
    simp only [hL k v w h, hY v w h]
  have h3 := tt_sum hTT hXm (-1 * m + ε * N (P τ) (P τ)) A (by
    intro w hw
    rw [eX]
    constructor
    · intro hwA
      have e := expect_eq_of_marginal hXm ((memA w).1 hwA).2
      rw [eX, eX, hkm] at e
      exact e.ge
    · intro hle
      by_contra hwA
      exact absurd (h1 w ((memW w).2 hw) hwA) (not_lt.2 hle))
  have e4 : ∑ w ∈ A, π.w w * (-1 * L k w + ε * Y w) = ε * ∑ w ∈ A, π.w w * Y w := by
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [hLA w hw]; ring
  rw [e4] at h3
  linarith

theorem qPlus_eq {q : Ω → κ} {P : Frame Ω} {v w : Ω} (h : qPlus q P v = qPlus q P w) :
    q v = q w ∧ cellCred q (P v) = cellCred q (P w) := by
  simpa [qPlus] using h

/-- **Total Trust w.r.t. `Q⁺` implies Value w.r.t. `Q`**, for strategies that depend only on the
expert's `Q`-marginal. Ties are allowed. -/
theorem valueQMarginal_of_totalTrustQ_qPlus {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : TotalTrustQ (qPlus q P) π P) : ValueQMarginal q π P := by
  classical
  intro n O S hO hS hrec j
  refine follow_ge h (fun i v w hvw => hO i v w (qPlus_eq hvw).1) ?_ ?_ hrec j
  · intro v w hvw
    obtain ⟨h1, h2⟩ := qPlus_eq hvw
    have hs : S v = S w := hS v w fun u => congrFun h2 u
    simp only [follow, hs]
    exact hO (S w) v w h1
  · intro v w hvw
    refine hS v w fun u => ?_
    rw [cellCred_eq_expect, cellCred_eq_expect]
    refine expect_eq_of_marginal (q := qPlus q P) ?_ hvw
    intro x y hxy
    simp only [(qPlus_eq hxy).1]

/-- A tie-free strategy depends only on the marginal. -/
theorem StrictlyRecommended.dependsOnMarginal {q : Ω → κ} {P : Frame Ω} {n : ℕ}
    {O : Fin n → Ω → ℝ} {S : Ω → Fin n} (hO : ∀ i, QMeasurable q (O i))
    (h : StrictlyRecommended P O S) : DependsOnMarginal q P S := by
  intro v w hvw
  by_contra hne
  have h1 := h v (S w) (Ne.symm hne)
  have h2 := h w (S v) hne
  rw [expect_eq_of_marginal (hO (S w)) hvw, expect_eq_of_marginal (hO (S v)) hvw] at h1
  linarith

/-- **Total Trust implies Value** (Dorst et al. 2021, Theorem 2.2, left to right). -/
theorem value_of_totalTrust {π : Credence Ω} {P : Frame Ω} (h : TotalTrust π P) : Value π P := by
  classical
  intro n O S hr hrec j
  have meas : ∀ X : Ω → ℝ, QMeasurable (id : Ω → Ω) X := fun X v w hvw => congrArg X hvw
  refine follow_ge ((totalTrustQ_id π P).2 h) (fun i => meas _) (meas _) ?_ hrec j
  intro v w hvw
  refine hr v w ?_
  have hc : ∀ (c : Credence Ω) (u : Ω), cellCred (id : Ω → Ω) c u = c.w u := by
    intro c u
    rw [cellCred_eq_expect]
    simp [expect]
  have hw : (P v).w = (P w).w := funext fun u => by rw [← hc, ← hc, hvw u]
  generalize P v = c at hw
  generalize P w = d at hw
  cases c; cases d
  simp only at hw
  subst hw
  rfl

private theorem upper_sum {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (hTT : TotalTrustQ q π P)
    {Y : Ω → ℝ} (hY : QMeasurable q Y) {n : ℕ} {O : Fin n → Ω → ℝ} {S : Ω → Fin n}
    {a b : Fin n → ℝ} (hO : ∀ i, QMeasurable q (O i))
    (hE : ∀ i w, expect (P w) (O i) = b i + a i * expect (P w) Y) (hrec : Recommended P O S)
    (hS : ∀ v w, expect (P v) Y = expect (P w) Y → S v = S w) (N : ℕ) :
    ∀ U : Finset Ω, U.card ≤ N → (∀ w ∈ U, 0 < π.w w) →
      (∀ v ∈ U, ∀ w, 0 < π.w w → expect (P v) Y ≤ expect (P w) Y → w ∈ U) →
      ∀ i, (∀ w ∈ U, a i ≤ a (S w)) → 0 ≤ ∑ w ∈ U, π.w w * (O (S w) w - O i w) := by
  classical
  have mono : ∀ v w, expect (P v) Y < expect (P w) Y → a (S v) ≤ a (S w) := by
    intro v w hlt
    have h1 := hrec v (S w)
    have h2 := hrec w (S v)
    rw [hE, hE] at h1 h2
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hlt)]
  induction N with
  | zero =>
    intro U hU _ _ i _
    rw [card_eq_zero.1 (Nat.le_zero.1 hU), sum_empty]
  | succ N ih =>
    intro U hU hpos hup i hi
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image U (fun w => expect (P w) Y) hne
    obtain ⟨k, hk⟩ : ∃ k, S w₀ = k := ⟨_, rfl⟩
    set U' := U.filter (fun w => expect (P w₀) Y < expect (P w) Y) with hU'
    have memU' : ∀ w, w ∈ U' ↔ w ∈ U ∧ expect (P w₀) Y < expect (P w) Y := fun w => by
      simp only [hU', mem_filter]
    have hcard : U'.card < U.card := card_lt_card (by
      refine (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨w₀, hw₀, ?_⟩
      intro h
      exact lt_irrefl _ ((memU' w₀).1 h).2)
    have h1 : 0 ≤ ∑ w ∈ U', π.w w * (O (S w) w - O k w) := by
      refine ih U' (by omega) (fun w hw => hpos w ((memU' w).1 hw).1) ?_ k ?_
      · intro v hv w hw hle
        obtain ⟨hvU, hvlt⟩ := (memU' v).1 hv
        exact (memU' w).2 ⟨hup v hvU w hw hle, lt_of_lt_of_le hvlt hle⟩
      · intro w hw
        rw [← hk]
        exact mono w₀ w ((memU' w).1 hw).2
    have h2 : ∑ w ∈ U', π.w w * (O (S w) w - O k w) = ∑ w ∈ U, π.w w * (O (S w) w - O k w) := by
      refine sum_subset (filter_subset _ _) fun w hw hn => ?_
      have hge := hmin w hw
      have heq : expect (P w) Y = expect (P w₀) Y :=
        le_antisymm (not_lt.1 fun h => hn ((memU' w).2 ⟨hw, h⟩)) hge
      rw [hS w w₀ heq, hk, sub_self, mul_zero]
    have h6 := hrec w₀ i
    rw [hk, hE, hE] at h6
    have h7 : 0 ≤ a k - a i := by
      have := hi w₀ hw₀
      rw [hk] at this; linarith
    -- tilt by a small multiple of `Y` so that the half-space cuts out exactly `U`
    have h3 : ∀ ε : ℝ, 0 < ε →
        (b k - b i + (a k - a i) * expect (P w₀) Y + ε * expect (P w₀) Y) * π.pr U ≤
          ∑ w ∈ U, π.w w * (O k w - O i w) + ε * ∑ w ∈ U, π.w w * Y w := by
      intro ε hε
      have hXm : QMeasurable q (fun w => 1 * (O k w - O i w) + ε * Y w) := fun v w h => by
        simp only [hO k v w h, hO i v w h, hY v w h]
      have hXE : ∀ w, expect (P w) (fun w => 1 * (O k w - O i w) + ε * Y w) =
          b k - b i + (a k - a i) * expect (P w) Y + ε * expect (P w) Y := fun w => by
        rw [expect_lin, expect_sub, hE, hE]; ring
      have h := tt_sum hTT hXm
        (b k - b i + (a k - a i) * expect (P w₀) Y + ε * expect (P w₀) Y) U (by
          intro w hw
          rw [hXE]
          constructor
          · intro hwU
            have h1 := mul_le_mul_of_nonneg_left (hmin w hwU) h7
            have h2 := mul_le_mul_of_nonneg_left (hmin w hwU) hε.le
            linarith
          · intro hle
            refine hup w₀ hw₀ w hw ?_
            by_contra hc
            rw [not_le] at hc
            have h1 := mul_le_mul_of_nonneg_left hc.le h7
            have h2 := mul_lt_mul_of_pos_left hc hε
            linarith)
      have e : ∑ w ∈ U, π.w w * (1 * (O k w - O i w) + ε * Y w) =
          ∑ w ∈ U, π.w w * (O k w - O i w) + ε * ∑ w ∈ U, π.w w * Y w := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [e] at h
      exact h
    have h5 : ∑ w ∈ U, π.w w * (O (S w) w - O i w) =
        ∑ w ∈ U, π.w w * (O (S w) w - O k w) + ∑ w ∈ U, π.w w * (O k w - O i w) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have h8 : 0 ≤ π.pr U := sum_nonneg fun w _ => π.nonneg w
    have h9 : 0 ≤ ∑ w ∈ U, π.w w * (O k w - O i w) := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨ε, hε1, hε2⟩ := ((small (∑ w ∈ U, π.w w * Y w - expect (P w₀) Y * π.pr U)
        (-∑ w ∈ U, π.w w * (O k w - O i w)) (by linarith)).and self_mem_nhdsWithin).exists
      have h10 := h3 ε hε2
      have h11 : 0 ≤ (b k - b i + (a k - a i) * expect (P w₀) Y) * π.pr U :=
        mul_nonneg (by linarith) h8
      linarith
    rw [h5, ← h2]
    linarith

/-- If the expert's expectations of all options are affine in the expert's expectation of one
`Q`-measurable quantity `Y`, and the strategy depends only on the latter, Total Trust w.r.t. `Q`
suffices. Ties are allowed. -/
theorem follow_ge_of_affine {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hTT : TotalTrustQ q π P) {Y : Ω → ℝ} (hY : QMeasurable q Y) {n : ℕ} {O : Fin n → Ω → ℝ}
    {S : Ω → Fin n} {a b : Fin n → ℝ} (hO : ∀ i, QMeasurable q (O i))
    (hE : ∀ i w, expect (P w) (O i) = b i + a i * expect (P w) Y)
    (hrec : Recommended P O S) (hS : ∀ v w, expect (P v) Y = expect (P w) Y → S v = S w)
    (j : Fin n) : expect π (O j) ≤ expect π (follow O S) := by
  classical
  have mono : ∀ v w, expect (P v) Y ≤ expect (P w) Y → a (S v) ≤ a (S w) := by
    intro v w hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [hS v w heq]
    have h1 := hrec v (S w)
    have h2 := hrec w (S v)
    rw [hE, hE] at h1 h2
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hlt)]
  have hneg : ∀ c : Credence Ω, expect c (fun w => -Y w) = -expect c Y := fun c => by
    simp [expect]
  set U : Finset Ω := univ.filter (fun w => 0 < π.w w ∧ a j ≤ a (S w)) with hU
  set V : Finset Ω := univ.filter (fun w => 0 < π.w w ∧ a (S w) < a j) with hV
  have memU : ∀ w, w ∈ U ↔ 0 < π.w w ∧ a j ≤ a (S w) := fun w => by simp [hU]
  have memV : ∀ w, w ∈ V ↔ 0 < π.w w ∧ a (S w) < a j := fun w => by simp [hV]
  have h1 := upper_sum hTT hY hO hE hrec hS U.card U le_rfl (fun w hw => ((memU w).1 hw).1)
    (fun v hv w hw hle => (memU w).2 ⟨hw, ((memU v).1 hv).2.trans (mono v w hle)⟩) j
    (fun w hw => ((memU w).1 hw).2)
  have h2 := upper_sum hTT (Y := fun w => -Y w) (fun v w h => by simp only [hY v w h])
    (a := fun i => -a i) (b := b) hO (fun i w => by rw [hE, hneg]; ring) hrec
    (fun v w h => hS v w (by rw [hneg, hneg] at h; linarith)) V.card V le_rfl
    (fun w hw => ((memV w).1 hw).1)
    (fun v hv w hw hle => (memV w).2 ⟨hw, lt_of_le_of_lt
      (mono w v (by rw [hneg, hneg] at hle; linarith)) ((memV v).1 hv).2⟩) j
    (fun w hw => neg_le_neg ((memV w).1 hw).2.le)
  have h3 : expect π (fun w => follow O S w - O j w) =
      ∑ w ∈ U, π.w w * (O (S w) w - O j w) + ∑ w ∈ V, π.w w * (O (S w) w - O j w) := by
    rw [hU, hV, sum_filter, sum_filter, ← sum_add_distrib]
    unfold expect follow
    refine sum_congr rfl fun w _ => ?_
    rcases (π.nonneg w).eq_or_lt with h0 | h0
    · simp [← h0]
    · by_cases hc : a j ≤ a (S w)
      · simp [h0, hc, not_lt.2 hc]
      · simp [h0, hc, not_le.1 hc]
  rw [expect_sub] at h3
  linarith

theorem expect_eq_sum_cellCred [DecidableEq κ] {q : Ω → κ} {X : Ω → ℝ} (hX : QMeasurable q X)
    (c : Credence Ω) : expect c X =
      ∑ u, cellCred q c u * (X u / ((univ.filter (fun v => q v = q u)).card : ℝ)) := by
  have h : ∀ u, cellCred q c u * (X u / ((univ.filter (fun v => q v = q u)).card : ℝ)) =
      ∑ v, if q u = q v then
        c.w v * (X v / ((univ.filter (fun x => q x = q v)).card : ℝ)) else 0 := by
    intro u
    rw [cellCred_eq_expect]
    unfold expect
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    beta_reduce
    by_cases hv : q v = q u
    · rw [ite_eq_left hv, ite_eq_left hv.symm, hX v u hv, hv]; ring
    · rw [ite_eq_right hv, ite_eq_right (Ne.symm hv)]; ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hne : ((univ.filter (fun x => q x = q v)).card : ℝ) ≠ 0 := by
    have : 0 < (univ.filter (fun x => q x = q v)).card := card_pos.2 ⟨v, by simp⟩
    exact_mod_cast this.ne'
  field_simp

/-- If the expert's `Q`-marginals lie on a line, Total Trust w.r.t. `Q` implies Value w.r.t. `Q`
for strategies that depend only on the expert's `Q`-marginal. Ties are allowed. -/
theorem valueQMarginal_of_collinear {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (hTT : TotalTrustQ q π P) (p d t : Ω → ℝ) (hline : ∀ w u, cellCred q (P w) u = p u + t w * d u) :
    ValueQMarginal q π P := by
  classical
  intro n O S hO hS hrec j
  let Y : Ω → ℝ := fun v => ∑ u, if q v = q u then d u else 0
  have hY : QMeasurable q Y := fun v w h => by simp only [Y, h]
  have hYE : ∀ w, expect (P w) Y = ∑ u, p u * d u + t w * ∑ u, d u ^ 2 := by
    intro w
    have e : expect (P w) Y = ∑ u, cellCred q (P w) u * d u := by
      simp only [expect, Y, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      unfold cellCred
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : q v = q u <;> simp [h]
    rw [e, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [hline]; ring
  by_cases hD : ∑ u, d u ^ 2 = 0
  · obtain ⟨j', -⟩ : ∃ w : Ω, π.w w ≠ 0 := by
      by_contra h
      push Not at h
      have := π.sum_one
      simp [h] at this
    have hd : ∀ u, d u = 0 := fun u =>
      pow_eq_zero_iff (two_ne_zero) |>.1
        ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (d x)).1 hD u (mem_univ u))
    have hm : ∀ v w u, cellCred q (P v) u = cellCred q (P w) u := fun v w u => by
      rw [hline, hline, hd u]; ring
    refine follow_ge_of_affine hTT hY (a := fun _ => 0) (b := fun i => expect (P j') (O i))
      hO ?_ hrec (fun v w _ => hS v w (hm v w)) j
    intro i w
    rw [expect_eq_of_marginal (hO i) (hm j' w)]; ring
  · let s : Fin n → Ω → ℝ := fun i u => O i u / ((univ.filter (fun v => q v = q u)).card : ℝ)
    have hOE : ∀ i w, expect (P w) (O i) = ∑ u, p u * s i u + t w * ∑ u, d u * s i u := by
      intro i w
      rw [expect_eq_sum_cellCred (hO i), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [hline]; simp only [s]; ring
    refine follow_ge_of_affine hTT hY
      (a := fun i => (∑ u, d u * s i u) / ∑ u, d u ^ 2)
      (b := fun i => ∑ u, p u * s i u -
        (∑ u, d u * s i u) / (∑ u, d u ^ 2) * ∑ u, p u * d u) hO ?_ hrec ?_ j
    · intro i w
      rw [hOE, hYE]
      field_simp
      ring
    · intro v w hvw
      rw [hYE, hYE] at hvw
      have ht : t v = t w := mul_right_cancel₀ hD (add_left_cancel hvw)
      exact hS v w fun u => by rw [hline, hline, ht]

/-- For a two-cell question, Total Trust w.r.t. `Q` implies Value w.r.t. `Q` for strategies that
depend only on the expert's `Q`-marginal. Ties are allowed. -/
theorem valueQMarginal_of_two_cells {q : Ω → Bool} {π : Credence Ω} {P : Frame Ω}
    (hTT : TotalTrustQ q π P) : ValueQMarginal q π P := by
  classical
  let Y : Ω → ℝ := fun w => if q w = true then 1 else 0
  refine valueQMarginal_of_collinear hTT (fun u => if q u = true then 0 else 1)
    (fun u => if q u = true then 1 else -1) (fun w => expect (P w) Y) ?_
  intro w u
  rw [cellCred_eq_expect]
  cases h : q u
  · simp only [Bool.false_eq_true, ite_false]
    have e := expect_affine (P w) (-1) 1 Y
    rw [show (1 : ℝ) + expect (P w) Y * -1 = 1 + -1 * expect (P w) Y by ring, ← e]
    congr 1
    funext x
    cases hx : q x <;> simp [Y, hx]
  · simp only [ite_true, zero_add, mul_one]
    rfl

end TrustingExpert
