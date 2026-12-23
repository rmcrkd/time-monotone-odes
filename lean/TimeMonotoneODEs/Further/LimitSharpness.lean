/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit

/-!
# (C) is sharp

Where (C) fails, the limit depends on the family of fields. For the fixed family `f`, the solutions
tend to the barrier (`singularLimit_tendsto_of_fixed`). For the family `f + √ε`, at some time at
which the barrier is continuous, they do not (`sharpness_limit`).

## References

* `maths/singular-limit.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- The right limit of the barrier is at most the strict barrier: a level at which `f s ·` is
negative is at or above the barrier just after `s`. -/
theorem rightLim_barrier_le_strictBarrier (hf : TimeMonotone f) (s : ℝ) :
    rightLim (barrier f ξ) s ≤ strictBarrier f ξ s := by
  refine le_sInf ?_
  rintro _ ⟨x, ⟨hξx, hx⟩, rfl⟩
  have h : ∀ᶠ u in 𝓝[>] s, f u x < 0 :=
    nhdsWithin_le_nhds ((hf.continuous_time x).continuousAt.eventually (gt_mem_nhds hx))
  obtain ⟨u, hu, hsu⟩ := (h.and self_mem_nhdsWithin).exists
  exact ((monotone_barrier hf).rightLim_le hsu).trans (barrier_le hξx hu.le)

/-- **(C) is sharp.** Where (C) fails, there is a time at which the barrier is continuous, but the
solutions of `ε x' = f (t, x) + √ε` do not tend to it. -/
theorem sharpness_limit (hf : TimeMonotone f) (hC : ¬ StrictBarrierEqRightLim f τ ξ) :
    ∃ t > τ, ContinuousAt (barrier f ξ) t ∧ ∀ φ,
      SingularFamily f τ ξ (fun ε t x ↦ f t x + √ε) φ →
        ¬ Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  have hmono := monotone_barrier (ξ := ξ) hf
  -- a level `M` between the two barriers just after some time `s`
  obtain ⟨s, hs, hne⟩ : ∃ s ≥ τ, strictBarrier f ξ s ≠ rightLim (barrier f ξ) s := by
    simpa [StrictBarrierEqRightLim] using hC
  obtain ⟨M, hM, hMs⟩ := EReal.lt_iff_exists_real_btwn.mp
    ((rightLim_barrier_le_strictBarrier hf s).lt_of_ne hne.symm)
  obtain ⟨u, hu, hsu⟩ := (((hmono.tendsto_rightLim s).eventually (gt_mem_nhds hM)).and
    self_mem_nhdsWithin).exists
  -- a time `t` just after `s` at which the barrier is continuous, and below `M`
  obtain ⟨t, htc, ht⟩ := (hmono.countable_not_continuousAt.dense_compl ℝ).exists_between hsu
  refine ⟨t, hs.trans_lt ht.1, not_not.mp htc, fun φ h hlim ↦ ?_⟩
  have hsmall : Tendsto (fun ε : ℝ ↦ √ε * (M - ξ)) (𝓝[>] 0) (𝓝 (√0 * (M - ξ))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  rw [Real.sqrt_zero, zero_mul] at hsmall
  obtain ⟨ε, ⟨hεM, hεs⟩, hε⟩ := (((hlim.eventually (gt_mem_nhds
    ((hmono ht.2.le).trans_lt hu))).and (hsmall.eventually (gt_mem_nhds (sub_pos.mpr ht.1)))).and
      self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  -- `f s ·` is non-negative on `[ξ, M]`, so there the speed is at least `1 / √ε`
  have hspeed := h.mul_sub_le (c := √ε) hε hs ht.1 (fun y hy ↦ ?_) hεM.le
  · have := mul_lt_mul_of_pos_left hεs (Real.sqrt_pos.mpr hε)
    rw [← mul_assoc, Real.mul_self_sqrt hε.le] at this
    exact hspeed.not_gt this
  · have hy0 : 0 ≤ f s y := not_lt.mp fun hneg ↦
      (sInf_le ⟨y, ⟨hy.1, hneg⟩, rfl⟩ : strictBarrier f ξ s ≤ y).not_gt
        ((EReal.coe_le_coe_iff.mpr hy.2).trans_lt hMs)
    linarith

end TimeMonotoneODEs
