/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# Uniqueness within the bounds

Two solutions within the bounds agree wherever both are defined; the barrier need not be finite.
The proof compares a solution `φ` with a time-advanced copy `t ↦ ψ (c t)` of another solution `ψ`,
where `c t = t + η (1 + (t - τ))` runs ahead of time and faster than it. Where the two meet, either
the copy is strictly faster, or their common level is a zero level up to the copy's time; then the
barrier keeps `φ` at or below that level, while the copy, being non-decreasing, stays at or above
it.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T₁ T₂ : ℝ} {φ ψ : ℝ → ℝ}

/-- The local step of the comparison. At a time `r` at which `φ` meets the time-advanced copy
`ψ ∘ c`, let `y` be their common level. If `f (c r) y > 0`, the copy is strictly faster than `φ` at
`r`. Otherwise `y` is a zero level up to the time `c r`, so the barrier keeps `φ` at or below `y`,
and the copy does not fall below it. -/
theorem eventually_le_comp (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T₁ φ) (bφ : WithinBounds f τ ξ T₁ φ)
    (hψ : IsSolution f τ ξ T₂ ψ) (bψ : WithinBounds f τ ξ T₂ ψ) {c : ℝ → ℝ} {k r : ℝ}
    (hk : 1 < k) (hc : HasDerivAt c k r) (hcm : Monotone c) (hr : r ∈ Ico τ T₁) (hrc : r < c r)
    (hcr : c r < T₂) (h : φ r = ψ (c r)) : ∀ᶠ t in 𝓝[>] r, φ t ≤ ψ (c t) := by
  have hτc : τ < c r := hr.1.trans_lt hrc
  rcases lt_or_ge 0 (f (c r) (φ r)) with hpos | hzero
  · have hφd : HasDerivWithinAt φ (f r (φ r)) (Ioi r) r :=
      (hφ.deriv r hr).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT_of_mem hr)
    have hψd : HasDerivAt (ψ ∘ c) (f (c r) (ψ (c r)) * k) r :=
      ((hψ.deriv (c r) ⟨hτc.le, hcr⟩).hasDerivAt (Ico_mem_nhds hτc hcr)).comp r hc
    have hlt : 0 < f (c r) (ψ (c r)) * k - f r (φ r) := by
      rw [← h]
      nlinarith [hf.mono (φ r) hrc.le]
    filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hψd.hasDerivWithinAt.sub hφd)).eventually (lt_mem_nhds hlt), self_mem_nhdsWithin]
      with t ht hrt
    have ht' : ψ (c r) - φ r < ψ (c t) - φ t := (slope_pos_iff hrt).mp ht
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hrc hr.2), nhdsWithin_le_nhds
      (hc.continuousAt.eventually (Ico_mem_nhds hτc hcr))] with t ht hct
    have htT : t ∈ Ico τ T₁ := ⟨hr.1.trans ht.1.le, ht.2.trans_le (min_le_right _ _)⟩
    have htc : t ≤ c r := (ht.2.trans_le (min_le_left _ _)).le
    calc φ t ≤ φ r := coe_le_barrier_iff.mp (bφ t htT).2 _
          ⟨(bφ r hr).1, (hf.mono _ htc).trans hzero⟩
      _ = ψ (c r) := h
      _ ≤ ψ (c t) := monotoneOn_of_withinBounds hf h₀ hψ bψ ⟨hτc.le, hcr⟩ hct (hcm ht.1.le)

/-- **Comparison with a time-advanced copy.** Let `φ` and `ψ` be solutions within the bounds, and
let `c` run ahead of time and faster than it. Then `φ ≤ ψ ∘ c`. -/
theorem le_comp_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T₁ φ) (bφ : WithinBounds f τ ξ T₁ φ)
    (hψ : IsSolution f τ ξ T₂ ψ) (bψ : WithinBounds f τ ξ T₂ ψ) {c : ℝ → ℝ} {k t₁ : ℝ}
    (hk : 1 < k) (hc : ∀ t, HasDerivAt c k t) (hcm : Monotone c) (htc : ∀ t ≥ τ, t < c t)
    (ht₁ : t₁ ∈ Ico τ T₁) (hct₁ : c t₁ < T₂) : φ t₁ ≤ ψ (c t₁) := by
  have hφm : Icc τ t₁ ⊆ Ico τ T₁ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hψm : MapsTo c (Icc τ t₁) (Ico τ T₂) := fun t ht ↦
    ⟨ht.1.trans (htc t ht.1).le, (hcm ht.2).trans_lt hct₁⟩
  have cφ : ContinuousOn φ (Icc τ t₁) := hφ.continuousOn.mono hφm
  have cψ : ContinuousOn (fun t ↦ ψ (c t)) (Icc τ t₁) :=
    hψ.continuousOn.comp (fun t _ ↦ (hc t).continuousAt.continuousWithinAt) hψm
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {t | φ t ≤ ψ (c t)})
    (inter_comm _ _ ▸ isClosed_Icc.isClosed_le cφ cψ) ?_ (fun r ⟨hle, hr⟩ ↦ ?_) ⟨ht₁.1, le_rfl⟩
  · exact hφ.init.trans_le (bψ _ (hψm ⟨le_rfl, ht₁.1⟩)).1
  have hrI : r ∈ Icc τ t₁ := Ico_subset_Icc_self hr
  rcases (show φ r ≤ ψ (c r) from hle).lt_or_eq with hlt | heq
  · have hnhds := Icc_mem_nhdsGT_of_mem hr
    exact (((cφ r hrI).mono_of_mem_nhdsWithin hnhds).eventually_lt
      ((cψ r hrI).mono_of_mem_nhdsWithin hnhds) hlt).mono fun _ ↦ le_of_lt
  · exact eventually_le_comp hf h₀ hφ bφ hψ bψ hk (hc r) hcm (hφm hrI) (htc r hr.1)
      (hψm hrI).2 heq

/-- A solution within the bounds is at or below any other one, wherever both are defined: compare it
with the copies advanced by `η (1 + (t - τ))`, and let `η → 0`. -/
theorem le_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T₁ φ) (bφ : WithinBounds f τ ξ T₁ φ)
    (hψ : IsSolution f τ ξ T₂ ψ) (bψ : WithinBounds f τ ξ T₂ ψ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ico τ (min T₁ T₂)) : φ t₁ ≤ ψ t₁ := by
  have ht₂ : t₁ < T₂ := ht₁.2.trans_le (min_le_right _ _)
  have hpos : ∀ t ≥ τ, 0 < 1 + (t - τ) := fun t ht ↦ by linarith
  have hlim : Tendsto (fun η ↦ t₁ + η * (1 + (t₁ - τ))) (𝓝[>] 0) (𝓝 t₁) :=
    ((by fun_prop : Continuous fun η ↦ t₁ + η * (1 + (t₁ - τ))).tendsto' 0 t₁ (by simp)).mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ η in 𝓝[>] (0 : ℝ), t₁ + η * (1 + (t₁ - τ)) ∈ Ico τ T₂ := by
    filter_upwards [hlim.eventually (gt_mem_nhds ht₂), self_mem_nhdsWithin] with η h (hη : 0 < η)
    exact ⟨ht₁.1.trans (le_add_of_nonneg_right (mul_pos hη (hpos t₁ ht₁.1)).le), h⟩
  refine ge_of_tendsto ((hψ.continuousOn t₁ ⟨ht₁.1, ht₂⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, hmem⟩)) ?_
  filter_upwards [hmem, self_mem_nhdsWithin] with η h (hη : 0 < η)
  refine le_comp_of_withinBounds hf h₀ hφ bφ hψ bψ (c := fun t ↦ t + η * (1 + (t - τ)))
    (k := 1 + η * 1) (by linarith) (fun t ↦ ?_) (fun s t hst ↦ ?_)
    (fun t ht ↦ lt_add_of_pos_right _ (mul_pos hη (hpos t ht)))
    ⟨ht₁.1, ht₁.2.trans_le (min_le_left _ _)⟩ h.2
  · exact (hasDerivAt_id' t).add ((((hasDerivAt_id' t).sub_const τ).const_add 1).const_mul η)
  · dsimp only
    gcongr

/-- **Uniqueness within the bounds**: two solutions within the bounds agree wherever both are
defined. -/
theorem eqOn_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T₁ φ) (bφ : WithinBounds f τ ξ T₁ φ)
    (hψ : IsSolution f τ ξ T₂ ψ) (bψ : WithinBounds f τ ξ T₂ ψ) :
    EqOn φ ψ (Ico τ (min T₁ T₂)) := fun _ ht ↦
  le_antisymm (le_of_withinBounds hf h₀ hφ bφ hψ bψ ht)
    (le_of_withinBounds hf h₀ hψ bψ hφ bφ (by rwa [min_comm]))

end TimeMonotoneODEs
