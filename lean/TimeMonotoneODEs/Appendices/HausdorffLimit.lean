/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.UniformLimit

/-!
# Hausdorff convergence up to a fixed time

Up to a time `T` at which the limit is continuous and finite, convergence of graphs in Attouch–Wets
distance gives convergence in the usual Hausdorff distance. For completed graphs, that is
Skorokhod's `M₂` convergence on `[τ, T]`.

## Main statements

* `tendsto_hausdorffDist_of_attouchWets`: the statement above, for any non-decreasing paths.
* `singularLimit_hausdorffDist`: the same for the singular limit.

## References

* `maths/3-singular-limit.md`
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

variable {ι : Type*} {l : Filter ι} {φ : ι → ℝ → EReal} {ψ : ℝ → EReal} {τ ξ : ℝ}

theorem tendsto_hausdorffDist_of_attouchWets (hinit : ∀ᶠ i in l, φ i τ = ξ)
    (hmono : ∀ᶠ i in l, MonotoneOn (φ i) (Ici τ)) (hψ : Monotone ψ) (hξψ : ∀ t, (ξ : EReal) ≤ ψ t)
    (h : TendstoAttouchWets (fun i ↦ graph (φ i) τ) l (completedGraph ψ τ ξ)) {T : ℝ} (hT : τ < T)
    (hc : ContinuousAt ψ T) (hfin : ψ T ≠ ⊤) :
    Tendsto (fun i ↦ hausdorffDist (graph (φ i) τ ∩ {p | p.1 ≤ T})
      (completedGraph ψ τ ξ ∩ {p | p.1 ≤ T})) l (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ψ T = M :=
    ⟨_, (EReal.coe_toReal hfin ((EReal.bot_lt_coe ξ).trans_le (hξψ T)).ne').symm⟩
  have hξM : ξ ≤ M := EReal.coe_le_coe_iff.mp (hM ▸ hξψ T)
  have hTM : (T, M) ∈ completedGraph ψ τ ξ :=
    ⟨hT.le, hξM, fun s hs ↦ hM ▸ hψ hs.2.le, fun s hs ↦ hM ▸ hψ (le_of_lt hs)⟩
  refine Metric.tendsto_nhds.mpr fun η' hη' ↦ ?_
  obtain ⟨η, hη, hηη'⟩ := exists_between hη'
  have hMη : ψ T < ((M + η / 2 : ℝ) : EReal) := hM ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
  have hMη' : ((M - η / 2 : ℝ) : EReal) < ψ T := hM ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
  -- just after `T`, the limit is still at most `M + η / 2`
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hMη))
  obtain ⟨δ, hδ, hδmin⟩ := exists_between (lt_min hδ₀ (half_pos hη))
  have hδδ₀ : δ < δ₀ := hδmin.trans_le (min_le_left _ _)
  have hδη : δ < η / 2 := hδmin.trans_le (min_le_right _ _)
  have hafter : ψ (T + δ) < ((M + η / 2 : ℝ) : EReal) :=
    hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδδ₀)
  have hlim := tendsto_of_attouchWets hinit hmono hψ hξψ h hT hc
  filter_upwards [hinit, hmono, hlim.eventually (gt_mem_nhds hMη),
    hlim.eventually (lt_mem_nhds hMη'), Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp h _
        (isCompact_Icc (a := (τ, ξ)) (b := (T, M + η / 2)))) δ hδ] with i hiτ him hi₁ hi₂ hi
  obtain ⟨y, hy⟩ : ∃ y : ℝ, φ i T = y := ⟨_, (EReal.coe_toReal
    (hi₁.trans (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans hi₂).ne').symm⟩
  rw [hy, EReal.coe_lt_coe_iff] at hi₁ hi₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine (hausdorffDist_le_of_mem_dist hη.le (fun q hq ↦ ?_) fun p hp ↦ ?_).trans_lt hηη'
  · -- from the graph to the completed graph
    have hq₁ : ξ ≤ q.2 := by
      have := him self_mem_Ici hq.1.1 hq.1.1
      rwa [hiτ, hq.1.2, EReal.coe_le_coe_iff] at this
    have hq₂ : q.2 ≤ y := by
      have := him hq.1.1 hT.le hq.2
      rwa [hy, hq.1.2, EReal.coe_le_coe_iff] at this
    have hd := hi q ⟨⟨hq.1.1, hq₁⟩, ⟨hq.2, hq₂.trans hi₁.le⟩⟩
    rw [infDist_zero_of_mem hq.1, Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hd
    obtain ⟨p, hp, hqp⟩ := (infDist_lt_iff ⟨_, hTM⟩).mp hd
    rcases le_or_gt p.1 T with hpT | hpT
    · exact ⟨p, ⟨hp, hpT⟩, by linarith⟩
    -- past `T`, take the point `(T, M)`
    refine ⟨(T, M), ⟨hTM, le_refl T⟩, ?_⟩
    have hp₁ : M ≤ p.2 := by
      have := hp.2.2.1 T ⟨hT.le, hpT⟩
      rwa [hM, EReal.coe_le_coe_iff] at this
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hqp
    have hqT : q.1 ≤ T := hq.2
    have hp₂ : p.2 < M + η / 2 :=
      EReal.coe_lt_coe_iff.mp ((hp.2.2.2 (T + δ) (by linarith [hqp.1.1])).trans_lt hafter)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    exact ⟨⟨by linarith [hqp.1.1], by linarith⟩, ⟨by linarith [hqp.2.1], by linarith [hqp.2.2]⟩⟩
  · -- from the completed graph to the graph
    have hp₁ : p.2 ≤ M := by
      rw [← EReal.coe_le_coe_iff, ← hM]
      refine ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi T))) ?_
      exact eventually_mem_nhdsWithin.mono fun s hs ↦ hp.1.2.2.2 s (lt_of_le_of_lt hp.2 hs)
    have hd := hi p ⟨⟨hp.1.1, hp.1.2.1⟩, ⟨hp.2, by linarith⟩⟩
    rw [infDist_zero_of_mem hp.1, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg infDist_nonneg] at hd
    obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff (s := graph (φ i) τ) ⟨(τ, ξ), le_rfl, hiτ⟩).mp hd
    rcases le_or_gt q.1 T with hqT | hqT
    · exact ⟨q, ⟨hq, hqT⟩, by linarith⟩
    refine ⟨(T, y), ⟨⟨hT.le, hy⟩, le_refl T⟩, ?_⟩
    have hq₁ : y ≤ q.2 := by
      have := him hT.le hq.1 hqT.le
      rwa [hy, hq.2, EReal.coe_le_coe_iff] at this
    have hpT : p.1 ≤ T := hp.2
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hpq
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    exact ⟨⟨by linarith [hpq.1.1], by linarith⟩, ⟨by linarith [hpq.2.1], by linarith⟩⟩

/-- **Corollary to Result 2, in Hausdorff distance.** If the graphs converge, as in
`singularLimit_graph`, and the barrier is continuous and finite at a time `T`, then up to `T` the
graphs of the solutions converge in Hausdorff distance to the completed graph of the barrier. -/
theorem singularLimit_hausdorffDist {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal}
    (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    {T : ℝ} (hT : τ < T)
    (hc : ContinuousAt (barrier f ξ) T) (hfin : barrier f ξ T ≠ ⊤) :
    Tendsto (fun ε ↦ hausdorffDist (graph (φ ε) τ ∩ {p | p.1 ≤ T})
      (completedGraph (barrier f ξ) τ ξ ∩ {p | p.1 ≤ T})) (𝓝[>] 0) (𝓝 0) :=
  tendsto_hausdorffDist_of_attouchWets
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ (h.solution _ hε).init)
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ h.monotoneOn hε)
    (monotone_barrier h.timeMonotone_limit) le_barrier hG hT hc hfin

end TimeMonotoneODEs
