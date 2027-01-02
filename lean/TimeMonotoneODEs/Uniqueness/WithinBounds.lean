/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.ForMathlib.Crossing

/-!
# Solutions that stay at or above the start are within the bounds

Let (Z) hold above `ξ`, and let the field be positive on the level `ξ` after `τ`. A solution that
stays at or above `ξ` does not rise above a zero level `y > ξ` (`IsSolution.le_of_nonpos`): it would
be above `y` at an earlier time `m`, and every level of `(ξ, φ m)` at which `f m ·` is not positive
is a critical value of the solution, a level `φ u` with `f u (φ u) = 0`. The critical values form a
null set (`volume_critical_values`), against (Z) at `y`. So the solution is within the bounds
(`IsSolution.withinBounds_of_ge`).

If `f τ ξ > 0`, every solution stays at or above `ξ` (`IsSolution.ge_start_of_pos`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

variable {T : ℝ} {φ : ℝ → ℝ}

/-- A solution which is at the level `z` at a time `u`, and not above it on `[a, u]`, has
`f u z ≥ 0`: otherwise it would have been above `z` just before `u`. -/
theorem nonneg_of_arrives_from_below (hφ : IsSolution f τ ξ T φ)
    {a u z : ℝ} (hu : u ∈ Ico τ T) (haτ : τ ≤ a) (hau : a < u) (hφu : φ u = z)
    (hbelow : ∀ t ∈ Icc a u, φ t ≤ z) : 0 ≤ f u z := by
  by_contra hneg
  have hd : HasDerivWithinAt φ (f u (φ u)) (Icc a u) u :=
    (hφ.deriv u hu).mono fun t ht ↦ ⟨haτ.trans ht.1, ht.2.trans_lt hu.2⟩
  rw [hφu] at hd
  obtain ⟨ε, hε, hgt⟩ := gt_left_of_deriv_neg hd (not_le.mp hneg)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max a (u - ε / 2) := ⟨_, rfl⟩
  have hat : a ≤ t := by rw [ht]; exact le_max_left _ _
  have htu : t < u := by rw [ht]; exact max_lt hau (by linarith)
  have htε : u - ε / 2 ≤ t := by rw [ht]; exact le_max_right _ _
  have h1 : φ u < φ t := hgt t ⟨hat, htu⟩ (by linarith)
  have h2 := hbelow t ⟨hat, htu.le⟩
  linarith

/-- A solution comes to each level between its start and `φ τ` at a time when the field is
non-negative there. So the field is non-negative at these levels from the time `τ` on. -/
theorem IsSolution.nonneg_of_mem_Ioo (hf : TimeMonotone f) {t₀ x₀ : ℝ}
    (hφ : IsSolution f t₀ x₀ T φ) {t y : ℝ} (hτ : τ ∈ Ioo t₀ T) (hy : y ∈ Ioo x₀ (φ τ))
    (ht : τ ≤ t) : 0 ≤ f t y := by
  have hsub : Icc t₀ τ ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
  obtain ⟨u, hu, hφu, hbelow⟩ := exists_first_reach (hφ.continuousOn.mono hsub)
    (by rw [hφ.init]; exact hy.1) hy.2.le hτ.1.le
  exact (nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow).trans
    (hf.mono y (hu.2.trans ht))

/-- The critical values of a solution on `[a, b]`, the levels `φ t` at times where
`f t (φ t) = 0`, form a null set: a one-dimensional Sard lemma. -/
theorem volume_critical_values (hφ : IsSolution f τ ξ T φ) {a b : ℝ}
    (hab : Icc a b ⊆ Ico τ T) : volume (φ '' {t | t ∈ Icc a b ∧ f t (φ t) = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (f t (φ t))) ?_ ?_
  · intro t ht
    exact (hφ.deriv t (hab ht.1)).mono fun u hu ↦ hab hu.1
  · intro t ht
    rw [ContinuousLinearMap.det_toSpanSingleton]
    exact ht.2

/-- At a level `x` where `ζ x` equals its essential upper limit and `f t x ≤ 0`, for every earlier
time `s < t`, the levels near `x` at which `f s ·` is not positive have positive measure. -/
theorem volume_pos_of_eq_essLimsup (hf : TimeMonotone f) {x s t : ℝ}
    (hx : zeroPath f x = essLimsup (zeroPath f) x) (hst : s < t) (ht : f t x ≤ 0) {ε : ℝ}
    (hε : 0 < ε) : 0 < volume {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} := by
  have hess : (s : EReal) < essLimsup (zeroPath f) x :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le (((le_zeroPath_iff hf).mpr ht).trans hx.le)
  -- frequently along `𝓝[≠] x ⊓ ae volume` the zero path exceeds `s`
  have hfreq : ∃ᶠ y in 𝓝[≠] x ⊓ ae volume, (s : EReal) < zeroPath f y :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hess
  refine pos_iff_ne_zero.mpr fun h0 ↦ hfreq ?_
  have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - ε) (x + ε) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᵐ y, y ∉ {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} :=
    measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [h1.filter_mono inf_le_left, h2.filter_mono inf_le_right] with y hy hy'
  exact not_lt.mpr ((zeroPath_lt_iff hf).mpr (not_le.mp fun h ↦ hy' ⟨hy, h⟩)).le

/-- The levels of `(ξ, φ m)` at which `f m ·` is not positive form a null set: each is a critical
value of the solution, as `0 ≤ f u z ≤ f m z ≤ 0` where it first reaches `z`. -/
theorem IsSolution.volume_nonpos_levels (hf : TimeMonotone f) (hφ : IsSolution f τ ξ T φ) {m : ℝ}
    (hm : m ∈ Ico τ T) : volume {z | z ∈ Ioo ξ (φ m) ∧ f m z ≤ 0} = 0 := by
  have hsub : Icc τ m ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hm.2⟩
  have cφ : ContinuousOn φ (Icc τ m) := hφ.continuousOn.mono hsub
  refine measure_mono_null (fun z hz ↦ ?_) (volume_critical_values hφ hsub)
  obtain ⟨u, hu, hφu, hbelow⟩ :=
    exists_first_reach cφ (by rw [hφ.init]; exact hz.1.1) hz.1.2.le hm.1
  refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
  rw [hφu]
  linarith [hf.mono z hu.2, hz.2,
    nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow]

/-- If a solution is above a level `y ≥ ξ` at the time `t₁`, then at some earlier time `m` it is
already above `y`, and `f m ·` is positive at almost every level of `(ξ, φ m)`. -/
theorem IsSolution.exists_volume_nonpos_levels (hf : TimeMonotone f) (hφ : IsSolution f τ ξ T φ)
    {t₁ y : ℝ} (ht₁ : t₁ ∈ Ico τ T) (hξy : ξ ≤ y) (hy : y < φ t₁) :
    ∃ m ∈ Ioo τ t₁, y < φ m ∧ volume {z | z ∈ Ioo ξ (φ m) ∧ f m z ≤ 0} = 0 := by
  obtain ⟨m, hm, hφm, -⟩ := exists_first_reach (z := (y + φ t₁) / 2)
    (hφ.continuousOn.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩) (by rw [hφ.init]; linarith)
    (by linarith) ht₁.1
  have hmt₁ : m < t₁ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  exact ⟨m, ⟨hm.1, hmt₁⟩, by linarith, hφ.volume_nonpos_levels hf ⟨hm.1.le, hmt₁.trans ht₁.2⟩⟩

/-- A solution does not rise above a zero level `y > ξ` at which (Z) holds. -/
theorem IsSolution.le_of_nonpos (hf : TimeMonotone f) (hφ : IsSolution f τ ξ T φ) {t₁ y : ℝ}
    (ht₁ : t₁ ∈ Ico τ T) (hξy : ξ < y) (hZ : zeroPath f y = essLimsup (zeroPath f) y)
    (hy : f t₁ y ≤ 0) : φ t₁ ≤ y := by
  by_contra hcon
  obtain ⟨m, hm, hym, hnull⟩ := hφ.exists_volume_nonpos_levels hf ht₁ hξy.le (not_le.mp hcon)
  have hε : 0 < min (y - ξ) (φ m - y) := lt_min (by linarith) (by linarith)
  refine (volume_pos_of_eq_essLimsup hf hZ hm.2 hy hε).ne' (measure_mono_null (fun z hz ↦ ?_) hnull)
  exact ⟨⟨by linarith [hz.1.1, min_le_left (y - ξ) (φ m - y)],
    by linarith [hz.1.2, min_le_right (y - ξ) (φ m - y)]⟩, hz.2⟩

/-- Under (Z), if the field is positive on the level `ξ` after `τ`, a solution that stays at or
above `ξ` is within the bounds. -/
theorem IsSolution.withinBounds_of_ge (hf : TimeMonotone f)
    (hZ : ∀ x > ξ, zeroPath f x = essLimsup (zeroPath f) x) (hξ : ∀ t > τ, 0 < f t ξ)
    (hφ : IsSolution f τ ξ T φ) (hge : ∀ t ∈ Ico τ T, ξ ≤ φ t) : WithinBounds f τ ξ T φ := by
  refine fun t ht ↦ ⟨hge t ht, coe_le_barrier_iff.mpr fun y hy ↦ ?_⟩
  rcases hy.1.lt_or_eq with hξy | rfl
  · exact hφ.le_of_nonpos hf ht hξy (hZ y hξy) hy.2
  · rcases ht.1.eq_or_lt with rfl | hτt
    · exact hφ.init.le
    · exact absurd hy.2 (hξ t hτt).not_ge

/-- If `f τ ξ > 0`, every solution stays at or above `ξ`: the field is positive on the level `ξ`
from `τ` on, so no solution leaves this level downward. -/
theorem IsSolution.ge_start_of_pos (hf : TimeMonotone f) (h : 0 < f τ ξ)
    (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) : ξ ≤ φ t₁ := by
  by_contra hcon
  have hsub : Icc τ t₁ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have cφ : ContinuousOn (fun t ↦ φ t - ξ) (Icc τ t₁) :=
    fun t ht ↦ ((hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub).sub continuousWithinAt_const
  -- the last time `r` at which the solution is at the level `ξ`
  obtain ⟨r, hr, hφr, hlt⟩ := exists_last_crossing cφ (by simp [hφ.init])
    (by linarith [not_le.mp hcon]) ht₁.1
  have hrT : r < T := hr.2.trans ht₁.2
  have hd := (hφ.deriv r ⟨hr.1, hrT⟩).mono (Ico_subset_Ico_left hr.1)
  rw [show φ r = ξ by linarith] at hd
  obtain ⟨η, hη, hgt⟩ := gt_right_of_deriv_gt hd (h.trans_le (hf.mono ξ hr.1)) hrT
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hr.2 (lt_add_of_pos_right r hη))
  have h1 := hgt t ⟨ht, ht'.trans_le (min_le_right _ _)⟩
  have h2 := hlt t ⟨ht, (ht'.trans_le (min_le_left _ _)).le⟩
  linarith

/-- A solution that rises from `ξ` to `φ s` passes almost every level between them at a point where
the field is positive: the other levels are critical values. -/
theorem IsSolution.ae_exists_pos (hφ : IsSolution f τ ξ T φ) {s : ℝ} (hs : s ∈ Ico τ T) :
    ∀ᵐ z, z ∈ Ioo ξ (φ s) → ∃ t ∈ Ioc τ s, φ t = z ∧ 0 < f t z := by
  have hsub : Icc τ s ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hs.2⟩
  have cφ : ContinuousOn φ (Icc τ s) := hφ.continuousOn.mono hsub
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_critical_values hφ hsub)] with z hz hzI
  obtain ⟨u, hu, hφu, hbelow⟩ := exists_first_reach cφ (by rw [hφ.init]; exact hzI.1) hzI.2.le hs.1
  have h₀ := nonneg_of_arrives_from_below hφ (hsub (Ioc_subset_Icc_self hu)) le_rfl hu.1 hφu hbelow
  refine ⟨u, hu, hφu, lt_of_le_of_ne h₀ fun h ↦ hz ⟨u, ⟨Ioc_subset_Icc_self hu, ?_⟩, hφu⟩⟩
  rw [hφu, ← h]

/-- A solution can be continued by any solution that starts from one of its points. -/
theorem IsSolution.join (hφ : IsSolution f τ ξ T φ) {s T' : ℝ} {ψ : ℝ → ℝ} (hs : s ∈ Ico τ T)
    (hψ : IsSolution f s (φ s) T' ψ) :
    ∃ χ, IsSolution f τ ξ T' χ ∧ EqOn χ ψ (Ico s T') := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, ∀ t, χ t = if t ≤ s then φ t else ψ t := ⟨_, fun _ ↦ rfl⟩
  have hleft : EqOn χ φ (Icc τ s) := fun t ht ↦ by simp [hχ, ht.2]
  have hright : EqOn χ ψ (Ico s T') := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hχ, hψ.init]
    · simp [hχ, h.not_ge]
  refine ⟨χ, ⟨(hleft ⟨le_rfl, hs.1⟩).trans hφ.init, fun t ht ↦ ?_⟩, hright⟩
  -- the join has the right derivative on each side of `s`
  refine (HasDerivWithinAt.union (s := Icc τ s) (t := Ico s T') ?_ ?_).mono
    fun r hr ↦ (le_total r s).imp (fun h ↦ ⟨hr.1, h⟩) fun h ↦ ⟨h, hr.2⟩
  · by_cases h : t ∈ Icc τ s
    · rw [hleft h]
      have hsub : Icc τ s ⊆ Ico τ T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hs.2⟩
      exact ((hφ.deriv t (hsub h)).mono hsub).congr_of_mem hleft h
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : t ∈ Ico s T'
    · rw [hright h]
      exact (hψ.deriv t h).congr_of_mem hright h
    · refine HasFDerivWithinAt.of_notMem_closure fun hc ↦ h ⟨?_, ht.2⟩
      exact (closure_minimal Ico_subset_Icc_self isClosed_Icc hc).1

end TimeMonotoneODEs
