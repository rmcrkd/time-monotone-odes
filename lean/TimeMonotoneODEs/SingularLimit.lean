/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit.Barriers
public import TimeMonotoneODEs.SingularLimit.Bounds
public import TimeMonotoneODEs.SingularLimit.Graph

/-!
# The singular limit

Time-monotone fields `g ε` converge to `f` uniformly on compact sets as `ε → 0`, and `φ ε` is a
maximal solution of `ε x' = g ε (t, x)`, `x (τ) = ξ`, between `ξ` and the barrier of `g ε`
(`SingularFamily`). The barrier may be infinite, and the solutions may blow up.

## Main statements

* `singularLimit_bounds`: at every `t > τ`, the lower limit of `φ ε t` is at least the barrier, and
  the upper limit at most the strict barrier.
* `singularLimit_tendsto`: under (Z) and (C), `φ ε t` tends to the barrier wherever it is
  continuous, from a start where `f > 0` or where a solution arrives from below.
* `singularLimit_graph`: then the graphs converge in Attouch–Wets distance to the completed graph of
  the barrier.

Both follow from the same statements for any start from which the two barriers agree
(`singularLimit_tendsto_of_barriers`, `singularLimit_graph_of_barriers`).

## References

* `maths/3-singular-limit.md`
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal} {τ ξ t : ℝ}

/-- **Result 2, the bounds.** The solutions of `ε x' = g ε (t, x)` lie, in the limit, between the
barrier and the strict barrier of the limit field. -/
theorem singularLimit_bounds (h : SingularFamily f τ ξ g φ) (ht : τ < t) :
    barrier f ξ t ≤ liminf (fun ε ↦ φ ε t) (𝓝[>] 0) ∧
      limsup (fun ε ↦ φ ε t) (𝓝[>] 0) ≤ strictBarrier f ξ t := by
  constructor
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨x, hax, hx⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    exact hax.trans_le (le_liminf_of_le (h := (h.eventually_lt ht hx).mono fun ε hε ↦ hε.le))
  · refine le_iInf₂ fun x ⟨hξx, hx⟩ ↦ ?_
    exact limsup_le_of_le (h := h.eventually_le ht.le hξx hx)

/-- If the barriers agree, the solutions tend to the barrier wherever it is continuous. -/
theorem singularLimit_tendsto_of_barriers (h : SingularFamily f τ ξ g φ)
    (hB : StrictBarrierEqRightLim f τ ξ) (ht : τ < t) (hc : ContinuousAt (barrier f ξ) t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  obtain ⟨h₁, h₂⟩ := singularLimit_bounds h ht
  rw [hB t ht.le, hc.continuousWithinAt.rightLim_eq] at h₂
  exact tendsto_of_le_liminf_of_limsup_le h₁ h₂

/-- If the barriers agree, the graphs of the solutions converge in Attouch–Wets distance to the
completed graph of the barrier. -/
theorem singularLimit_graph_of_barriers (h : SingularFamily f τ ξ g φ)
    (hB : StrictBarrierEqRightLim f τ ξ) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hmono := monotone_barrier (ξ := ξ) h.timeMonotone_limit
  refine tendstoAttouchWets_graph (hε.mono fun ε hε ↦ (h.solution ε hε).init)
    (hε.mono fun ε hε ↦ (h.solution ε hε).continuousOn) (hε.mono fun ε hε ↦ h.monotoneOn hε)
    hmono le_barrier (fun t ht y hy ↦ h.eventually_lt ht hy) fun s hs t hst y hy ↦ ?_
  have h₁ := ((singularLimit_bounds h hs).2.trans_eq (hB s hs.le)).trans (hmono.rightLim_le hst)
  exact (eventually_lt_of_limsup_lt (h₁.trans_lt hy)).mono fun ε hε ↦ hε.le

/-- **Result 2, at each time.** Under (Z) and (C), from a start where the field is positive, or
where a solution arrives from below, the solutions tend to the barrier wherever it is continuous. -/
theorem singularLimit_tendsto (h : SingularFamily f τ ξ g φ) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (hs : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) (ht : τ < t)
    (hc : ContinuousAt (barrier f ξ) t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) :=
  singularLimit_tendsto_of_barriers h
    (strictBarrierEqRightLim_of_start h.timeMonotone_limit hZ hC hs) ht hc

/-- **Result 2, as graphs.** Under the same hypotheses, the graphs of the solutions converge in
Attouch–Wets distance to the completed graph of the barrier. -/
theorem singularLimit_graph (h : SingularFamily f τ ξ g φ) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (hs : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ) :=
  singularLimit_graph_of_barriers h (strictBarrierEqRightLim_of_start h.timeMonotone_limit hZ hC hs)

end TimeMonotoneODEs
