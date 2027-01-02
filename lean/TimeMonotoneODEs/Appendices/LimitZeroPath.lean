/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit

/-!
# The singular limit without (Z) and (C)

The limit holds without (Z) and (C) if the zero paths of the fields converge at every level at or
above the start, or if the field is the same for every `ε`.

## Main statements

* `singularLimit_tendsto_of_zeroPath`, `singularLimit_graph_of_zeroPath`: if the zero paths
  converge, the solutions tend to the barrier wherever it is continuous, and so do their graphs.
* `singularLimit_tendsto_of_fixed`, `singularLimit_graph_of_fixed`: if the field is the same for
  every `ε`, the solutions tend to the barrier at every `t > τ`, and so do their graphs.

## References

* `maths/3-singular-limit.md`
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal} {τ ξ t : ℝ}

/-- If the zero paths converge, the solutions are in the end at or below the barrier at any later
time: a zero level of `f` at the later time is one of `g ε` now. -/
theorem SingularFamily.eventually_le_of_zeroPath (h : SingularFamily f τ ξ g φ)
    (hζ : ∀ x ≥ ξ, Tendsto (fun ε ↦ zeroPath (g ε) x) (𝓝[>] 0) (𝓝 (zeroPath f x)))
    {s y : ℝ} (hs : τ ≤ s) (hst : s < t) (hy : barrier f ξ t < y) :
    ∀ᶠ ε in 𝓝[>] 0, φ ε s ≤ y := by
  obtain ⟨z, h₁⟩ := iInf_lt_iff.mp hy
  obtain ⟨hz, hzy⟩ := iInf_lt_iff.mp h₁
  have hsz : (s : EReal) < zeroPath f z :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le (le_zeroPath hz.2)
  filter_upwards [self_mem_nhdsWithin, (hζ z hz.1).eventually (lt_mem_nhds hsz)] with ε hε hεz
  exact (h.bounds ε hε s hs).2.trans ((barrier_le hz.1
    ((le_zeroPath_iff (h.timeMonotone ε hε)).mp hεz.le)).trans hzy.le)

/-- If the zero paths converge, the solutions tend to the barrier wherever it is continuous. -/
theorem singularLimit_tendsto_of_zeroPath (h : SingularFamily f τ ξ g φ)
    (hζ : ∀ x ≥ ξ, Tendsto (fun ε ↦ zeroPath (g ε) x) (𝓝[>] 0) (𝓝 (zeroPath f x)))
    (ht : τ < t) (hc : ContinuousAt (barrier f ξ) t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  refine tendsto_of_le_liminf_of_limsup_le (singularLimit_bounds h ht).1
    (le_of_forall_gt fun a ha ↦ ?_)
  obtain ⟨y, hy, hya⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨s, hs, hts⟩ := (((hc.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi t))).exists
  exact (limsup_le_of_le (h := h.eventually_le_of_zeroPath hζ ht.le hts hs)).trans_lt hya

/-- If the zero paths converge, the graphs converge to the completed graph of the barrier. -/
theorem singularLimit_graph_of_zeroPath (h : SingularFamily f τ ξ g φ)
    (hζ : ∀ x ≥ ξ, Tendsto (fun ε ↦ zeroPath (g ε) x) (𝓝[>] 0) (𝓝 (zeroPath f x))) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact tendstoAttouchWets_graph (hε.mono fun ε hε ↦ (h.solution ε hε).init)
    (hε.mono fun ε hε ↦ (h.solution ε hε).continuousOn) (hε.mono fun ε hε ↦ h.monotoneOn hε)
    (monotone_barrier h.timeMonotone_limit) le_barrier (fun t ht y hy ↦ h.eventually_lt ht hy)
    fun s hs t hst y hy ↦ h.eventually_le_of_zeroPath hζ hs.le hst hy

/-- If the field is the same for every `ε`, the solutions tend to the barrier at every `t > τ`. -/
theorem singularLimit_tendsto_of_fixed (h : SingularFamily f τ ξ (fun _ ↦ f) φ) (ht : τ < t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) :=
  tendsto_of_le_liminf_of_limsup_le (singularLimit_bounds h ht).1
    (limsup_le_of_le (h := eventually_mem_nhdsWithin.mono fun ε hε ↦ (h.bounds ε hε t ht.le).2))

/-- If the field is the same for every `ε`, the graphs converge to the completed graph of the
barrier. -/
theorem singularLimit_graph_of_fixed (h : SingularFamily f τ ξ (fun _ ↦ f) φ) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ) :=
  singularLimit_graph_of_zeroPath h fun _ _ ↦ tendsto_const_nhds

end TimeMonotoneODEs
