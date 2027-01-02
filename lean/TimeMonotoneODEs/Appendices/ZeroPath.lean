/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit.Barriers
public import TimeMonotoneODEs.Basic

/-!
# The zero path

What time-monotonicity alone says about the zero path `ζ`, and what more a field that is strictly
increasing in time gives.

## Main statements

* `upperSemicontinuous_iff_exists_zeroPath`: the zero paths of time-monotone fields are exactly the
  upper semicontinuous functions.
* `lt_barrier_iff`: the barrier is the inverse of the running maximum of the zero path.
* `strictBarrier_lt_iff`: the same for the strict barrier and the strict zero path.
* `continuousWithinAt_barrier`, `continuousWithinAt_strictBarrier`: the barrier is left-continuous,
  and the strict barrier is right-continuous.
* `continuousAt_zeroPath`: `ζ` is continuous at a level where `f` is negative before `ζ`.
* `eq_essLimsup_of_tendsto`: (Z) holds at a level where `ζ` is continuous from one side.
* `StrictInTime`: if each `f · x` is strictly increasing, then `ζ` is continuous, (Z) and (C) hold,
  and the barrier is strictly increasing.

## References

* `maths/appendices/a-zero-path.md`
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Every upper semicontinuous `ζ` is the zero path of a time-monotone field: the distance to its
hypograph, or the constant `1` if that is empty. -/
theorem exists_zeroPath_eq {ζ : ℝ → EReal} (hζ : UpperSemicontinuous ζ) :
    ∃ f, TimeMonotone f ∧ zeroPath f = ζ := by
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = {p | (p.1 : EReal) ≤ ζ p.2} := ⟨_, rfl⟩
  have hmem (t x : ℝ) : (t, x) ∈ K ↔ (t : EReal) ≤ ζ x := by rw [hK]; rfl
  -- a field that is not positive exactly on the hypograph has zero path `ζ`
  suffices h : ∃ f, TimeMonotone f ∧ ∀ t x, f t x ≤ 0 ↔ (t, x) ∈ K by
    obtain ⟨f, hf, hfK⟩ := h
    have hle (t x : ℝ) : (t : EReal) ≤ zeroPath f x ↔ (t : EReal) ≤ ζ x := by
      rw [le_zeroPath_iff hf, hfK, hmem]
    refine ⟨f, hf, funext fun x ↦ le_antisymm ?_ ?_⟩ <;> by_contra h <;>
      obtain ⟨t, ht₁, ht₂⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp h)
    · exact ht₁.not_ge ((hle t x).mp ht₂.le)
    · exact ht₁.not_ge ((hle t x).mpr ht₂.le)
  rcases K.eq_empty_or_nonempty with hemp | hne
  · exact ⟨fun _ _ ↦ 1, ⟨continuous_const, fun _ _ _ _ ↦ le_rfl⟩, fun t x ↦ by simp [hemp]⟩
  have hcl : IsClosed K := by
    have h := (upperSemicontinuous_iff_isClosed_hypograph.mp hζ).preimage
      (continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst) :
        Continuous fun p : ℝ × ℝ ↦ (p.2, (p.1 : EReal)))
    rwa [hK]
  refine ⟨fun t x ↦ infDist (t, x) K, ⟨continuous_infDist_pt K, fun s t hst x ↦ ?_⟩, fun t x ↦ ?_⟩
  · -- `K` holds every earlier point at the same level
    refine (le_infDist hne).mpr fun p hp ↦ ?_
    have hp' : (p.1 - (t - s), p.2) ∈ K :=
      (hmem _ _).mpr ((EReal.coe_le_coe_iff.mpr (by linarith)).trans ((hmem _ _).mp hp))
    refine (infDist_le_dist_of_mem hp').trans_eq ?_
    simp only [Prod.dist_eq, Real.dist_eq]
    ring_nf
  · rw [hcl.mem_iff_infDist_zero hne]
    exact ⟨fun h ↦ le_antisymm h infDist_nonneg, le_of_eq⟩

/-- **The zero paths of time-monotone fields** are exactly the upper semicontinuous functions. -/
theorem upperSemicontinuous_iff_exists_zeroPath {ζ : ℝ → EReal} :
    UpperSemicontinuous ζ ↔ ∃ f, TimeMonotone f ∧ zeroPath f = ζ :=
  ⟨exists_zeroPath_eq, fun ⟨_, hf, h⟩ ↦ h ▸ upperSemicontinuous_zeroPath hf⟩

/-- **The barrier is the inverse of the running maximum of the zero path:** the barrier at the time
`t` is above `x` exactly when `ζ < t` on `[ξ, x]`. -/
theorem lt_barrier_iff (hf : TimeMonotone f) {t x : ℝ} (hx : ξ ≤ x) :
    (x : EReal) < barrier f ξ t ↔ ∀ y ∈ Icc ξ x, zeroPath f y < t := by
  simp only [zeroPath_lt_iff hf]
  refine ⟨fun h y hy ↦ pos_of_lt_barrier hy.1 ((EReal.coe_le_coe_iff.mpr hy.2).trans_lt h),
    fun h ↦ ?_⟩
  -- the field is still positive just above `x`
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (nhdsWithin_le_nhds
    ((hf.continuous_level t).continuousAt.eventually (lt_mem_nhds (h x ⟨hx, le_rfl⟩))))
  refine (EReal.coe_lt_coe_iff.mpr hu).trans_le (coe_le_barrier_iff.mpr fun y hy ↦ ?_)
  by_contra hyu
  rcases le_total y x with hyx | hyx
  · exact (h y ⟨hy.1, hyx⟩).not_ge hy.2
  · exact (show 0 < f t y from hsub ⟨hyx, not_le.mp hyu⟩).not_ge hy.2

/-- In the same way, the strict barrier at the time `t` is below `x` exactly when `t` is before the
supremum of the strict zero path over `[ξ, x)`. -/
theorem strictBarrier_lt_iff (hf : TimeMonotone f) {t x : ℝ} :
    strictBarrier f ξ t < x ↔ (t : EReal) < ⨆ y ∈ Ico ξ x, strictZeroPath f y := by
  simp only [strictBarrier, iInf_lt_iff, lt_iSup_iff, lt_strictZeroPath_iff hf,
    EReal.coe_lt_coe_iff, mem_Ico, exists_prop]
  exact exists_congr fun y ↦ by tauto

/-- Where the barrier is finite, the field vanishes on it, from a start with `f τ ξ ≥ 0`. -/
theorem eq_zero_of_barrier_eq (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {t x : ℝ} (ht : τ ≤ t)
    (hx : barrier f ξ t = x) : f t x = 0 := by
  have hξx : ξ ≤ x := EReal.coe_le_coe_iff.mp (hx ▸ le_barrier t)
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (nonneg_of_le_barrier hf h₀ ht hξx hx.ge)
  -- otherwise the field is positive up to a level above `x`
  have h₁ : (x : EReal) < barrier f ξ t := (lt_barrier_iff hf hξx).mpr fun y hy ↦ by
    rw [zeroPath_lt_iff hf]
    rcases hy.2.eq_or_lt with rfl | hyx
    · exact hpos
    · exact pos_of_lt_barrier hy.1 (hx ▸ EReal.coe_lt_coe_iff.mpr hyx)
  exact h₁.ne' hx

/-- The zero path is continuous at a level where the field is negative at every time before it. -/
theorem continuousAt_zeroPath (hf : TimeMonotone f) {x : ℝ}
    (hx : ∀ t : ℝ, (t : EReal) < zeroPath f x → f t x < 0) : ContinuousAt (zeroPath f) x := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨fun y hy ↦ ?_, upperSemicontinuous_zeroPath hf x⟩
  obtain ⟨t, hyt, ht⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  exact ((hf.continuous_level t).continuousAt.eventually (gt_mem_nhds (hx t ht))).mono
    fun z hz ↦ hyt.trans_le (le_zeroPath hz.le)

/-- (Z) holds at a level where the zero path is continuous from one side. -/
theorem eq_essLimsup_of_tendsto (hf : TimeMonotone f) {x : ℝ}
    (h : Tendsto (zeroPath f) (𝓝[<] x) (𝓝 (zeroPath f x)) ∨
      Tendsto (zeroPath f) (𝓝[>] x) (𝓝 (zeroPath f x))) :
    zeroPath f x = essLimsup (zeroPath f) x := by
  refine le_antisymm ?_
    (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x)
  have hne (s : Set ℝ) (hs : ∀ U ∈ 𝓝[s] x, volume U ≠ 0) : NeBot (𝓝[s] x ⊓ ae volume) := by
    refine inf_neBot_iff.mpr fun {U} hU {V} hV ↦ ?_
    by_contra hUV
    refine hs U hU (measure_mono_null (fun y hy ↦ ?_) (mem_ae_iff.mp hV))
    exact fun hyV ↦ hUV ⟨y, hy, hyV⟩
  rw [essLimsup_eq_sup]
  rcases h with h | h
  · have := hne (Iio x) fun U hU ↦ by
      obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
      refine ((?_ : 0 < volume (Ioo l x)).trans_le (measure_mono hsub)).ne'
      simpa using hl
    exact (h.mono_left inf_le_left).limsup_eq.ge.trans le_sup_left
  · have := hne (Ioi x) fun U hU ↦ by
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
      refine ((?_ : 0 < volume (Ioo x u)).trans_le (measure_mono hsub)).ne'
      simpa using hu
    exact (h.mono_left inf_le_left).limsup_eq.ge.trans le_sup_right

/-- A non-decreasing zero path is right-continuous. -/
theorem continuousWithinAt_zeroPath_of_monotone (hf : TimeMonotone f) (hm : Monotone (zeroPath f))
    (x : ℝ) : ContinuousWithinAt (zeroPath f) (Ici x) x :=
  tendsto_order.mpr ⟨fun _ h ↦ eventually_mem_nhdsWithin.mono fun _ hy ↦ h.trans_le (hm hy),
    fun a h ↦ nhdsWithin_le_nhds (upperSemicontinuous_zeroPath hf x a h)⟩

/-- (Z) holds if the zero path is right-continuous. -/
theorem zeroPathEqEssLimsup_of_rightContinuous (hf : TimeMonotone f)
    (h : ∀ x, ContinuousWithinAt (zeroPath f) (Ici x) x) : ZeroPathEqEssLimsup f := fun x ↦
  eq_essLimsup_of_tendsto hf (Or.inr ((h x).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)))

/-- The zero path of a field that is non-increasing in the level is non-decreasing. -/
theorem monotone_zeroPath_of_antitone (ha : ∀ t, Antitone (f t)) : Monotone (zeroPath f) :=
  fun _ _ h ↦ iSup₂_le fun t ht ↦ le_zeroPath ((ha t h).trans ht)

/-- A field that is non-increasing in the level has (Z). -/
theorem zeroPathEqEssLimsup_of_antitone (hf : TimeMonotone f) (ha : ∀ t, Antitone (f t)) :
    ZeroPathEqEssLimsup f :=
  zeroPathEqEssLimsup_of_rightContinuous hf
    (continuousWithinAt_zeroPath_of_monotone hf (monotone_zeroPath_of_antitone ha))

/-- The barrier is left-continuous: the zero path attains its maximum on `[ξ, x]`, so if every level
of `[ξ, x]` is open at the time `t`, they are all open just before `t`. -/
theorem continuousWithinAt_barrier (hf : TimeMonotone f) (t : ℝ) :
    ContinuousWithinAt (barrier f ξ) (Iic t) t := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ eventually_mem_nhdsWithin.mono
    fun s hs ↦ (monotone_barrier hf hs).trans_lt ha⟩
  rcases lt_or_ge a ξ with h | h
  · exact .of_forall fun s ↦ h.trans_le (le_barrier s)
  obtain ⟨x, hax, hxt⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  have hξx : ξ ≤ x := EReal.coe_le_coe_iff.mp (h.trans hax.le)
  obtain ⟨y, hy, hmax⟩ := ((upperSemicontinuous_zeroPath hf).upperSemicontinuousOn _).exists_isMaxOn
    (nonempty_Icc.mpr hξx) isCompact_Icc
  obtain ⟨s, hys, hst⟩ := EReal.lt_iff_exists_real_btwn.mp ((lt_barrier_iff hf hξx).mp hxt y hy)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hst))] with r hr
  exact hax.trans ((lt_barrier_iff hf hξx).mpr fun z hz ↦
    ((hmax hz).trans_lt hys).trans (EReal.coe_lt_coe_iff.mpr hr))

/-- The strict barrier is right-continuous: a level at which the field is negative at the time `t`
is still one just after `t`. -/
theorem continuousWithinAt_strictBarrier (hf : TimeMonotone f) (t : ℝ) :
    ContinuousWithinAt (strictBarrier f ξ) (Ici t) t := by
  have hmono : Monotone (strictBarrier f ξ) := fun s r hsr ↦
    le_iInf₂ fun x hx ↦ strictBarrier_le hx.1 ((hf.mono x hsr).trans_lt hx.2)
  refine tendsto_order.mpr ⟨fun a ha ↦ eventually_mem_nhdsWithin.mono
    fun s hs ↦ ha.trans_le (hmono hs), fun a ha ↦ ?_⟩
  obtain ⟨x, h⟩ := iInf_lt_iff.mp ha
  obtain ⟨hx, hxa⟩ := iInf_lt_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hf.continuous_time x).continuousAt.eventually (gt_mem_nhds hx.2))] with s hs
  exact (strictBarrier_le hx.1 hs).trans_lt hxa

section StrictInTime

/-- A field that is strictly increasing in time at every level. -/
def StrictInTime (f : ℝ → ℝ → ℝ) : Prop := ∀ x, StrictMono fun t ↦ f t x

variable (hs : StrictInTime f)
include hs

/-- If each `f · x` is strictly increasing, the zero path is continuous. -/
theorem StrictInTime.continuous_zeroPath (hf : TimeMonotone f) : Continuous (zeroPath f) :=
  continuous_iff_continuousAt.mpr fun x ↦ continuousAt_zeroPath hf fun t ht ↦ by
    obtain ⟨s, hts, hsx⟩ := EReal.lt_iff_exists_real_btwn.mp ht
    exact (hs x (EReal.coe_lt_coe_iff.mp hts)).trans_le ((le_zeroPath_iff hf).mp hsx.le)

/-- If each `f · x` is strictly increasing, (Z) holds. -/
theorem StrictInTime.zeroPathEqEssLimsup (hf : TimeMonotone f) : ZeroPathEqEssLimsup f := fun _ ↦
  eq_essLimsup_of_tendsto hf (Or.inr ((hs.continuous_zeroPath hf).continuousAt.mono_left
    nhdsWithin_le_nhds))

/-- If each `f · x` is strictly increasing, the strict zero path is the zero path. -/
theorem StrictInTime.strictZeroPath_eq (hf : TimeMonotone f) : strictZeroPath f = zeroPath f := by
  refine funext fun x ↦ le_antisymm (iSup₂_le fun t ht ↦ le_zeroPath ht.le) ?_
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨s, hcs, hsx⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  obtain ⟨t, hst, ht⟩ := EReal.lt_iff_exists_real_btwn.mp hsx
  exact hcs.trans ((lt_strictZeroPath_iff hf).mpr
    ((hs x (EReal.coe_lt_coe_iff.mp hst)).trans_le ((le_zeroPath_iff hf).mp ht.le)))

/-- If each `f · x` is strictly increasing, (C) holds. -/
theorem StrictInTime.essLimsupEqLimsupStrict (hf : TimeMonotone f) :
    EssLimsupEqLimsupStrict f := fun x ↦ by
  refine le_antisymm ?_ (limsup_le_essLimsup_le hf x).1
  rw [hs.strictZeroPath_eq hf, (hs.continuous_zeroPath hf).continuousAt.limsup_eq]
  exact (limsup_le_essLimsup_le hf x).2

/-- If each `f · x` is strictly increasing, the strict barrier is at most the barrier at any later
time. -/
theorem StrictInTime.strictBarrier_le {s t : ℝ} (hst : s < t) :
    strictBarrier f ξ s ≤ barrier f ξ t := by
  exact le_iInf₂ fun x hx ↦ TimeMonotoneODEs.strictBarrier_le hx.1 ((hs x hst).trans_le hx.2)

/-- If each `f · x` is strictly increasing, the barriers agree from every start. -/
theorem StrictInTime.strictBarrierEqRightLim (hf : TimeMonotone f) :
    StrictBarrierEqRightLim f τ ξ := fun s _ ↦ by
  refine le_antisymm ?_ (rightLim_barrier_le_strictBarrier hf s)
  exact ge_of_tendsto ((monotone_barrier hf).tendsto_rightLim s)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hs.strictBarrier_le ht)

/-- If each `f · x` is strictly increasing, and `f · ξ` is positive after `τ`, then the barrier is
strictly increasing from `τ` on, as long as it is finite. -/
theorem StrictInTime.strictMonoOn_barrier (hf : TimeMonotone f) (hξ : ∀ t > τ, 0 < f t ξ) :
    StrictMonoOn (barrier f ξ) {t | τ ≤ t ∧ barrier f ξ t ≠ ⊤} := by
  rintro s ⟨hτs, -⟩ t ⟨-, ht⟩ hst
  obtain ⟨x, hx⟩ : ∃ x : ℝ, barrier f ξ t = x :=
    ⟨_, (EReal.coe_toReal ht ((EReal.bot_lt_coe ξ).trans_le (le_barrier t)).ne').symm⟩
  have hξx : ξ ≤ x := EReal.coe_le_coe_iff.mp (hx ▸ le_barrier t)
  -- `x` is a zero level at the time `t`, so `f s x < 0`, and `f s ·` is negative just below `x`
  have hxt : f t x ≤ 0 := by
    by_contra hpos
    refine absurd hx (ne_of_gt ((lt_barrier_iff hf hξx).mpr fun y hy ↦ (zeroPath_lt_iff hf).mpr ?_))
    rcases hy.2.eq_or_lt with rfl | hyx
    · exact not_le.mp hpos
    · exact pos_of_lt_barrier hy.1 (hx ▸ EReal.coe_lt_coe_iff.mpr hyx)
  have hξx' : ξ < x := hξx.lt_of_ne fun h ↦ (hξ t (hτs.trans_lt hst)).not_ge (h ▸ hxt)
  have hev : ∀ᶠ y in 𝓝[<] x, f s y < 0 := nhdsWithin_le_nhds
    ((hf.continuous_level s).continuousAt.eventually (gt_mem_nhds ((hs x hst).trans_le hxt)))
  obtain ⟨y, hy, hyI⟩ := (hev.and (Ioo_mem_nhdsLT hξx')).exists
  rw [hx]
  exact (barrier_le hyI.1.le hy.le).trans_lt (EReal.coe_lt_coe_iff.mpr hyI.2)

end StrictInTime

end TimeMonotoneODEs
