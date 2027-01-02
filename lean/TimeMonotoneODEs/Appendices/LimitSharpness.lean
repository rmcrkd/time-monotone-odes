/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.MaximalSolution
public import TimeMonotoneODEs.SingularLimit

/-!
# What the limit needs from one start

Where the two barriers do not agree, the limit depends on the family of fields. For the fixed family
`f`, the solutions tend to the barrier (`singularLimit_tendsto_of_fixed`). For the family `f + √ε`,
at some time at which the barrier is continuous, they do not (`exists_not_tendsto_add_sqrt`). So the
barriers agree exactly when the solutions of every family tend to the barrier wherever it is
continuous (`strictBarrierEqRightLim_iff_tendsto`).

## References

* `maths/3-singular-limit.md`; `maths/appendices/i-conditions.md`, Proposition 11
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Where the barriers do not agree, there is a time at which the barrier is continuous, but the
solutions of `ε x' = f (t, x) + √ε` do not tend to it. -/
theorem exists_not_tendsto_add_sqrt (hf : TimeMonotone f) (hB : ¬ StrictBarrierEqRightLim f τ ξ) :
    ∃ t > τ, ContinuousAt (barrier f ξ) t ∧ ∀ φ,
      SingularFamily f τ ξ (fun ε t x ↦ f t x + √ε) φ →
        ¬ Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  have hmono := monotone_barrier (ξ := ξ) hf
  -- a level `M` between the two barriers just after some time `s`
  obtain ⟨s, hs, hne⟩ : ∃ s ≥ τ, strictBarrier f ξ s ≠ rightLim (barrier f ξ) s := by
    simpa [StrictBarrierEqRightLim] using hB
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
      (strictBarrier_le hy.1 hneg).not_gt
        ((EReal.coe_le_coe_iff.mpr hy.2).trans_lt hMs)
    linarith

/-- Adding to the field a constant that tends to zero gives fields that converge to it. -/
theorem SingularFamily.of_add_const (hf : TimeMonotone f) {c : ℝ → ℝ} {φ : ℝ → ℝ → EReal}
    (hc : Tendsto c (𝓝[>] 0) (𝓝 0))
    (hφ : ∀ ε > 0, IsMaximalSolution (fun t x ↦ (f t x + c ε) / ε) τ ξ (φ ε))
    (hb : ∀ ε > 0, ∀ t ≥ τ, φ ε t ∈ Icc (ξ : EReal) (barrier (fun t x ↦ f t x + c ε) ξ t)) :
    SingularFamily f τ ξ (fun ε t x ↦ f t x + c ε) φ where
  timeMonotone ε _ := hf.add_const (c ε)
  tendsto := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun η hη p ↦ ⟨univ, univ_mem, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hc η hη] with ε hε q _
    simpa [uncurry, Real.dist_eq] using hε
  solution := hφ
  bounds := hb

/-- For constants `c ε ≥ 0` that tend to zero, the fields `f + c ε` have solutions as in the
singular limit. -/
theorem exists_singularFamily_add_const (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {c : ℝ → ℝ}
    (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (hc₀ : ∀ ε > 0, 0 ≤ c ε) :
    ∃ φ, SingularFamily f τ ξ (fun ε t x ↦ f t x + c ε) φ := by
  have hex (ε : ℝ) (hε : 0 < ε) := exists_isMaximalSolution (τ := τ) (ξ := ξ)
    ((hf.add_const (c ε)).div_const hε) (div_nonneg (add_nonneg h₀ (hc₀ ε hε)) hε.le)
  choose! φ hφ using hex
  exact ⟨φ, .of_add_const hf hc (fun ε hε ↦ (hφ ε hε).1)
    fun ε hε ↦ by simpa only [barrier_div_const hε] using (hφ ε hε).2⟩

/-- **The limit from one start.** If `f τ ξ ≥ 0`, the barriers agree exactly when, for every family
of fields `g ε → f`, the solutions tend to the barrier at every time at which it is continuous. -/
theorem strictBarrierEqRightLim_iff_tendsto (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) :
    StrictBarrierEqRightLim f τ ξ ↔ ∀ g φ, SingularFamily f τ ξ g φ →
      ∀ t > τ, ContinuousAt (barrier f ξ) t →
        Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  refine ⟨fun hB g φ h t ht hc ↦ singularLimit_tendsto_of_barriers h hB ht hc, fun H ↦ ?_⟩
  by_contra hB
  obtain ⟨t, ht, hc, hnot⟩ := exists_not_tendsto_add_sqrt hf hB
  obtain ⟨φ, h⟩ := exists_singularFamily_add_const hf h₀ (c := fun ε ↦ √ε)
    (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    fun ε _ ↦ Real.sqrt_nonneg ε
  exact hnot φ h (H _ φ h t ht hc)

end TimeMonotoneODEs
