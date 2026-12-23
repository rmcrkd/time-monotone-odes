/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Convergence of graphs

Paths `φ i` that are continuous and non-decreasing in time, and may become infinite, are compared
with a non-decreasing limit `ψ`, which may jump. If they converge to `ψ` up to a small shift in
time, their graphs converge in Attouch–Wets distance to the completed graph of `ψ`
(`tendstoAttouchWets_graph`).

## Main definitions

* `graph φ τ`: the points `(t, φ t)` of the plane with `t ≥ τ` and `φ t` finite.
* `completedGraph ψ τ ξ`: the graph of `ψ` from `τ` on, with a vertical segment across each jump,
  and one at `τ` from `ξ`.
* `TendstoAttouchWets S l A`: the sets `S i` converge to `A` in Attouch–Wets distance: the distance
  from a point to `S i` tends to its distance to `A`, uniformly on bounded sets of points.
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

/-- The graph of a path from `τ` on: the points `(t, φ t)` of the plane at which `φ t` is finite. -/
def graph (φ : ℝ → EReal) (τ : ℝ) : Set (ℝ × ℝ) := {p | τ ≤ p.1 ∧ φ p.1 = p.2}

/-- The completed graph of a non-decreasing `ψ` from `(τ, ξ)`: the points `(t, x)` such that `ψ` is
at most `x` before `t`, and at least `x` after `t`. So above each time `t` it is the segment between
the left and right limits of `ψ`, where the left limit at `τ` is `ξ`. -/
def completedGraph (ψ : ℝ → EReal) (τ ξ : ℝ) : Set (ℝ × ℝ) :=
  {p | τ ≤ p.1 ∧ ξ ≤ p.2 ∧ (∀ s ∈ Ico τ p.1, ψ s ≤ p.2) ∧ ∀ s > p.1, (p.2 : EReal) ≤ ψ s}

/-- Convergence of closed sets in Attouch–Wets distance: the distance functions converge, uniformly
on bounded sets. In a proper space, such as the plane, this is locally uniform convergence. -/
def TendstoAttouchWets {ι X : Type*} [PseudoMetricSpace X] (S : ι → Set X) (l : Filter ι)
    (A : Set X) : Prop :=
  TendstoLocallyUniformly (fun i p ↦ infDist p (S i)) (fun p ↦ infDist p A) l

/-- Distance functions are `1`-Lipschitz, so it is enough that they converge at each point. -/
theorem tendstoAttouchWets_of_tendsto {ι X : Type*} [PseudoMetricSpace X] {S : ι → Set X}
    {l : Filter ι} {A : Set X} (h : ∀ p, Tendsto (fun i ↦ infDist p (S i)) l (𝓝 (infDist p A))) :
    TendstoAttouchWets S l A := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε p ↦
    ⟨ball p (ε / 3), ball_mem_nhds p (by positivity), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h p) (ε / 3) (by positivity)] with i hi q hq
  rw [mem_ball] at hq
  have h1 := infDist_le_infDist_add_dist (s := A) (x := q) (y := p)
  have h2 := infDist_le_infDist_add_dist (s := A) (x := p) (y := q)
  have h3 := infDist_le_infDist_add_dist (s := S i) (x := q) (y := p)
  have h4 := infDist_le_infDist_add_dist (s := S i) (x := p) (y := q)
  rw [dist_comm p q] at h2 h4
  rw [Real.dist_eq, abs_lt] at hi ⊢
  constructor <;> linarith [hi.1, hi.2]

variable {ι : Type*} {l : Filter ι} {φ : ι → ℝ → EReal} {ψ : ℝ → EReal} {τ ξ : ℝ}

/-- Every point `(t, x)` of the completed graph is a limit of points of the graphs: just before `t`
the paths are at most just above `x`, and just after `t` at least just below `x`, so in between they
pass close to `x`. -/
theorem eventually_exists_mem_graph (hinit : ∀ᶠ i in l, φ i τ = ξ)
    (hcont : ∀ᶠ i in l, ContinuousOn (φ i) (Ici τ))
    (hlow : ∀ t > τ, ∀ y : ℝ, (y : EReal) < ψ t → ∀ᶠ i in l, (y : EReal) < φ i t)
    (hup : ∀ s > τ, ∀ t > s, ∀ y : ℝ, ψ t < y → ∀ᶠ i in l, φ i s ≤ y)
    {p : ℝ × ℝ} (hp : p ∈ completedGraph ψ τ ξ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ q ∈ graph (φ i) τ, dist p q < δ := by
  obtain ⟨t, x⟩ := p
  obtain ⟨hτt, hξx, hbefore, hafter⟩ := hp
  simp only at hτt hξx hbefore hafter
  have hx₁ : ((x - δ / 2 : ℝ) : EReal) < x := EReal.coe_lt_coe_iff.mpr (by linarith)
  have hx₂ : (x : EReal) < ((x + δ / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  -- a time `a` just before `t`, or `τ`
  obtain ⟨a, haτ, hat, hta, ha⟩ : ∃ a, τ ≤ a ∧ a ≤ t ∧ t - δ < a ∧
      ∀ᶠ i in l, φ i a ≤ ((x + δ / 2 : ℝ) : EReal) := by
    rcases hτt.eq_or_lt with rfl | hlt
    · refine ⟨τ, le_rfl, le_rfl, by linarith, hinit.mono fun i hi ↦ ?_⟩
      rw [hi]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · obtain ⟨a, ha₁, ha₂⟩ := exists_between (max_lt hlt (by linarith : t - δ < t))
      obtain ⟨b, hb₁, hb₂⟩ := exists_between ha₂
      have haτ := (le_max_left _ _).trans_lt ha₁
      exact ⟨a, haτ.le, ha₂.le, (le_max_right _ _).trans_lt ha₁,
        hup a haτ b hb₁ _ ((hbefore b ⟨(haτ.trans hb₁).le, hb₂⟩).trans_lt hx₂)⟩
  have hb := hlow (t + δ / 2) (by linarith) _ (hx₁.trans_le (hafter (t + δ / 2) (by linarith)))
  filter_upwards [hcont, ha, hb] with i hc ha hb
  -- between `a` and `t + δ / 2` the path takes a value within `δ / 2` of `x`
  obtain ⟨s, hs, hs₁, hs₂⟩ : ∃ s ∈ Icc a (t + δ / 2),
      ((x - δ / 2 : ℝ) : EReal) ≤ φ i s ∧ φ i s ≤ ((x + δ / 2 : ℝ) : EReal) := by
    rcases le_total ((x - δ / 2 : ℝ) : EReal) (φ i a) with h | h
    · exact ⟨a, ⟨le_rfl, by linarith⟩, h, ha⟩
    · obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc (by linarith : a ≤ t + δ / 2)
        (hc.mono fun u hu ↦ haτ.trans hu.1) ⟨h, hb.le⟩
      exact ⟨s, hs, hsx.ge, hsx.le.trans (hx₁.trans hx₂).le⟩
  lift φ i s to ℝ using
    ⟨(hs₂.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe _).trans_le hs₁).ne'⟩ with y hy
  rw [EReal.coe_le_coe_iff] at hs₁ hs₂
  refine ⟨(s, y), ⟨haτ.trans hs.1, hy.symm⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by linarith, by linarith⟩⟩

/-- A cluster point of points of the graphs is on the completed graph. -/
theorem mem_completedGraph_of_mapClusterPt {l' : Filter ι} (hl : l' ≤ l)
    (hξ : ∀ᶠ i in l, ∀ t ≥ τ, (ξ : EReal) ≤ φ i t) (hmono : ∀ᶠ i in l, MonotoneOn (φ i) (Ici τ))
    (hψ : Monotone ψ)
    (hlow : ∀ t > τ, ∀ y : ℝ, (y : EReal) < ψ t → ∀ᶠ i in l, (y : EReal) < φ i t)
    (hup : ∀ s > τ, ∀ t > s, ∀ y : ℝ, ψ t < y → ∀ᶠ i in l, φ i s ≤ y)
    {q : ι → ℝ × ℝ} (hq : ∀ᶠ i in l', q i ∈ graph (φ i) τ) {p : ℝ × ℝ}
    (hp : MapClusterPt p l' q) : p ∈ completedGraph ψ τ ξ := by
  have hfreq {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : p ∈ U) : ∃ᶠ i in l', q i ∈ U :=
    hp.frequently (hU.mem_nhds hpU)
  have hτ : τ ≤ p.1 := by
    by_contra h
    obtain ⟨i, hi, hiq⟩ := ((hfreq (isOpen_lt continuous_fst continuous_const)
      (not_le.mp h)).and_eventually hq).exists
    exact absurd hiq.1 (not_le.mpr hi)
  refine ⟨hτ, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra h
    obtain ⟨i, ⟨hi, hiq⟩, hiξ⟩ := (((hfreq (isOpen_lt continuous_snd continuous_const)
      (not_le.mp h)).and_eventually hq).and_eventually (hξ.filter_mono hl)).exists
    have h1 := hiξ _ hiq.1
    rw [hiq.2, EReal.coe_le_coe_iff] at h1
    exact absurd h1 (not_le.mpr hi)
  · by_contra h
    obtain ⟨y, hy₁, hy₂⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
    obtain ⟨u, hu₁, hu₂⟩ := exists_between hs.2
    have hτu := hs.1.trans_lt hu₁
    obtain ⟨i, ⟨⟨hi, hiq⟩, hiu⟩, him⟩ := (((hfreq
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_snd continuous_const))
      ⟨hu₂, EReal.coe_lt_coe_iff.mp hy₁⟩).and_eventually hq).and_eventually
      ((hlow u hτu y (hy₂.trans_le (hψ hu₁.le))).filter_mono hl)).and_eventually
      (hmono.filter_mono hl) |>.exists
    have h1 := hiu.trans_le (him hτu.le hiq.1 (le_of_lt hi.1))
    rw [hiq.2, EReal.coe_lt_coe_iff] at h1
    exact lt_asymm h1 hi.2
  · by_contra h
    obtain ⟨y, hy₁, hy₂⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
    obtain ⟨u, hu₁, hu₂⟩ := exists_between hs
    have hτu := hτ.trans_lt hu₁
    obtain ⟨i, ⟨⟨hi, hiq⟩, hiu⟩, him⟩ := (((hfreq
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd))
      ⟨hu₁, EReal.coe_lt_coe_iff.mp hy₂⟩).and_eventually hq).and_eventually
      ((hup u hτu s hu₂ y hy₁).filter_mono hl)).and_eventually (hmono.filter_mono hl) |>.exists
    have h1 := (him hiq.1 hτu.le (le_of_lt hi.1)).trans hiu
    rw [hiq.2, EReal.coe_le_coe_iff] at h1
    exact absurd h1 (not_le.mpr hi.2)

/-- Continuous non-decreasing paths from `(τ, ξ)` whose lower limits are at least `ψ`, and whose
upper limits are at most `ψ` at any later time, converge as graphs to the completed graph of `ψ`. -/
theorem tendstoAttouchWets_graph (hinit : ∀ᶠ i in l, φ i τ = ξ)
    (hcont : ∀ᶠ i in l, ContinuousOn (φ i) (Ici τ)) (hmono : ∀ᶠ i in l, MonotoneOn (φ i) (Ici τ))
    (hψ : Monotone ψ) (hξψ : ∀ t, (ξ : EReal) ≤ ψ t)
    (hlow : ∀ t > τ, ∀ y : ℝ, (y : EReal) < ψ t → ∀ᶠ i in l, (y : EReal) < φ i t)
    (hup : ∀ s > τ, ∀ t > s, ∀ y : ℝ, ψ t < y → ∀ᶠ i in l, φ i s ≤ y) :
    TendstoAttouchWets (fun i ↦ graph (φ i) τ) l (completedGraph ψ τ ξ) := by
  have hξ : ∀ᶠ i in l, ∀ t ≥ τ, (ξ : EReal) ≤ φ i t := by
    filter_upwards [hinit, hmono] with i h1 h2 t ht
    exact h1 ▸ h2 self_mem_Ici ht ht
  have hne : (completedGraph ψ τ ξ).Nonempty :=
    ⟨(τ, ξ), le_rfl, le_rfl, fun s hs ↦ absurd hs.2 hs.1.not_gt, fun s _ ↦ hξψ s⟩
  refine tendstoAttouchWets_of_tendsto fun p ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- otherwise points of the graphs within `a` of `p` have a cluster point on the completed graph
    by_contra hcon
    have hfreq : ∃ᶠ i in l, ∃ q ∈ graph (φ i) τ,
        dist p q ≤ (a + infDist p (completedGraph ψ τ ξ)) / 2 := by
      refine ((not_eventually.mp hcon).and_eventually hinit).mono fun i ⟨hi, hiτ⟩ ↦ ?_
      obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff (s := graph (φ i) τ) ⟨(τ, ξ), le_rfl, hiτ⟩).mp
        ((not_lt.mp hi).trans_lt (by linarith : a < (a + infDist p (completedGraph ψ τ ξ)) / 2))
      exact ⟨q, hq, hpq.le⟩
    set P := fun i ↦ ∃ q ∈ graph (φ i) τ, dist p q ≤ (a + infDist p (completedGraph ψ τ ξ)) / 2
    have : NeBot (l ⊓ 𝓟 {i | P i}) := frequently_mem_iff_neBot.mp hfreq
    have hex : ∀ i, ∃ q, P i → q ∈ graph (φ i) τ ∧
        dist p q ≤ (a + infDist p (completedGraph ψ τ ξ)) / 2 := fun i ↦ by
      by_cases h : P i
      · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
      · exact ⟨p, fun h' ↦ absurd h' h⟩
    choose q hq using hex
    have hqP : ∀ᶠ i in l ⊓ 𝓟 {i | P i}, P i := mem_inf_of_right (mem_principal_self _)
    obtain ⟨z, hz, hzq⟩ := (isCompact_closedBall p
      ((a + infDist p (completedGraph ψ τ ξ)) / 2)).exists_mapClusterPt (f := l ⊓ 𝓟 {i | P i})
      (u := q) (le_principal_iff.mpr (hqP.mono fun i hi ↦ by
        rw [mem_closedBall, dist_comm]; exact (hq i hi).2))
    have h1 := infDist_le_dist_of_mem (x := p) (mem_completedGraph_of_mapClusterPt inf_le_left hξ
      hmono hψ hlow hup (hqP.mono fun i hi ↦ (hq i hi).1) hzq)
    rw [mem_closedBall, dist_comm] at hz
    linarith
  · obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff hne).mp ha
    filter_upwards [eventually_exists_mem_graph hinit hcont hlow hup hq (sub_pos.mpr hpq)]
      with i ⟨z, hz, hqz⟩
    exact (infDist_le_dist_of_mem hz).trans_lt (by linarith [dist_triangle p q z])

end TimeMonotoneODEs
