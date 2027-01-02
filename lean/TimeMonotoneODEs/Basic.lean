/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Defs

/-!
# Time-monotone ODEs: basic facts

Basic facts about the barrier, the bounds, the zero path and (Z): the field is positive below the
barrier and vanishes on it, the barrier is non-decreasing, a solution within the bounds is
non-decreasing, `f t x > 0` exactly when `t` is past the zero path of `x`, and the zero path is
upper semicontinuous. So it is at least its essential upper limit, which is at least the upper limit
of the strict zero path (`limsup_le_essLimsup_le`): (Z) and (C) are the two equalities.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

section barrier

theorem TimeMonotone.continuous_level (hf : TimeMonotone f) (t : ℝ) :
    Continuous fun x ↦ f t x :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem TimeMonotone.continuous_time (hf : TimeMonotone f) (x : ℝ) : Continuous fun t ↦ f t x :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

/-- At each level `x`, the field is non-decreasing in time. -/
theorem TimeMonotone.mono (hf : TimeMonotone f) (x : ℝ) : Monotone fun t ↦ f t x :=
  fun _ _ hst ↦ hf.monotone hst x

/-- If the field is positive on the level `ξ` after `τ`, it is at least `0` at the start. -/
theorem TimeMonotone.nonneg_of_forall_gt (hf : TimeMonotone f) (hξ : ∀ t > τ, 0 < f t ξ) :
    0 ≤ f τ ξ :=
  ge_of_tendsto ((hf.continuous_time ξ).continuousWithinAt (s := Ioi τ) (x := τ)).tendsto
    (eventually_mem_nhdsWithin.mono fun t ht ↦ (hξ t ht).le)

/-- A level is at or below the barrier exactly when it is at or below every level from `ξ` on
at which `f t ·` is not positive. -/
theorem coe_le_barrier_iff {t x : ℝ} :
    (x : EReal) ≤ barrier f ξ t ↔ ∀ y, ξ ≤ y ∧ f t y ≤ 0 → x ≤ y := by
  simp [barrier]

theorem le_barrier (t : ℝ) : (ξ : EReal) ≤ barrier f ξ t :=
  coe_le_barrier_iff.mpr fun _ hy ↦ hy.1

theorem barrier_le {t x : ℝ} (hξx : ξ ≤ x) (hx : f t x ≤ 0) : barrier f ξ t ≤ x :=
  iInf₂_le x ⟨hξx, hx⟩

theorem strictBarrier_le {t x : ℝ} (hξx : ξ ≤ x) (hx : f t x < 0) : strictBarrier f ξ t ≤ x :=
  iInf₂_le x ⟨hξx, hx⟩

/-- Below the barrier the field is positive: `f t x > 0` for `ξ ≤ x < barrier t`. -/
theorem pos_of_lt_barrier {t x : ℝ} (hx : ξ ≤ x) (hxb : (x : EReal) < barrier f ξ t) : 0 < f t x :=
  not_le.mp fun h ↦ (barrier_le hx h).not_gt hxb

/-- Up to the barrier the field is non-negative: by continuity from the positive levels below, or at
`ξ` itself from `f τ ξ ≥ 0`. -/
theorem nonneg_of_le_barrier (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {t x : ℝ} (ht : τ ≤ t)
    (hξx : ξ ≤ x) (hx : (x : EReal) ≤ barrier f ξ t) : 0 ≤ f t x := by
  rcases eq_or_lt_of_le hξx with h | h
  · rw [← h]
    exact le_trans h₀ (hf.mono ξ ht)
  · by_contra hneg
    have hev : ∀ᶠ y in 𝓝 x, f t y < 0 :=
      (hf.continuous_level t).continuousAt.eventually (gt_mem_nhds (not_le.mp hneg))
    obtain ⟨y, ⟨hyneg, hyξ⟩, hyx⟩ :=
      (((hev.and (eventually_gt_nhds h)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio x))).exists
    exact (pos_of_lt_barrier hyξ.le ((EReal.coe_lt_coe_iff.mpr hyx).trans_le hx)).not_gt hyneg

/-- The barrier is non-decreasing: a zero level at a time is one at every earlier time. -/
theorem monotone_barrier (hf : TimeMonotone f) : Monotone (barrier f ξ) := fun _ _ hst ↦
  le_iInf₂ fun x hx ↦ barrier_le hx.1 ((hf.mono x hst).trans hx.2)

/-- The right limit of the barrier is at most the strict barrier: a level at which `f s ·` is
negative is at or above the barrier just after `s`. -/
theorem rightLim_barrier_le_strictBarrier (hf : TimeMonotone f) (s : ℝ) :
    Function.rightLim (barrier f ξ) s ≤ strictBarrier f ξ s := by
  refine le_iInf₂ fun x ⟨hξx, hx⟩ ↦ ?_
  have h : ∀ᶠ u in 𝓝[>] s, f u x < 0 :=
    nhdsWithin_le_nhds ((hf.continuous_time x).continuousAt.eventually (gt_mem_nhds hx))
  obtain ⟨u, hu, hsu⟩ := (h.and self_mem_nhdsWithin).exists
  exact ((monotone_barrier hf).rightLim_le hsu).trans (barrier_le hξx hu.le)

end barrier

section bounds

variable {T : ℝ} {φ : ℝ → ℝ}

theorem IsSolution.continuousOn (hφ : IsSolution f τ ξ T φ) : ContinuousOn φ (Ico τ T) :=
  fun t ht ↦ (hφ.deriv t ht).continuousWithinAt

/-- Along a solution within the bounds the field is non-negative. -/
theorem nonneg_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hW : WithinBounds f τ ξ T φ) {t : ℝ} (ht : t ∈ Ico τ T) : 0 ≤ f t (φ t) :=
  nonneg_of_le_barrier hf h₀ ht.1 (hW t ht).1 (hW t ht).2

/-- A solution of `x' = g (t, x)` that does not fall below its start `ξ` has `g τ ξ ≥ 0`. -/
theorem IsSolution.nonneg_start {g : ℝ → ℝ → ℝ} (hφ : IsSolution g τ ξ T φ) (hT : τ < T)
    (hge : ∀ t ∈ Ico τ T, ξ ≤ φ t) : 0 ≤ g τ ξ := by
  have hd := ((hφ.deriv τ ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ), hφ.init] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  rw [slope_def_field, hφ.init]
  exact div_nonneg (sub_nonneg.mpr (hge t ⟨ht.1.le, ht.2⟩)) (sub_nonneg.mpr ht.1.le)

/-- A solution along which the field is non-negative is non-decreasing. -/
theorem IsSolution.monotoneOn (hφ : IsSolution f τ ξ T φ)
    (hnn : ∀ t ∈ Ico τ T, 0 ≤ f t (φ t)) : MonotoneOn φ (Ico τ T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico τ T) hφ.continuousOn
    (f' := fun t ↦ f t (φ t)) ?_ ?_
  · intro t ht
    rw [interior_Ico] at ht ⊢
    exact (hφ.deriv t (Ioo_subset_Ico_self ht)).mono Ioo_subset_Ico_self
  · intro t ht
    rw [interior_Ico] at ht
    exact hnn t (Ioo_subset_Ico_self ht)

/-- A solution within the bounds is non-decreasing. -/
theorem monotoneOn_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T φ) (hW : WithinBounds f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  hφ.monotoneOn fun _ ht ↦ nonneg_of_withinBounds hf h₀ hW ht

end bounds

section zeroPath

theorem le_zeroPath {x t : ℝ} (h : f t x ≤ 0) : (t : EReal) ≤ zeroPath f x :=
  le_iSup₂ (f := fun (t : ℝ) (_ : f t x ≤ 0) ↦ (t : EReal)) t h

/-- `f t x > 0` exactly when `t` is past the zero path of `x`. -/
theorem zeroPath_lt_iff (hf : TimeMonotone f) {x t : ℝ} : zeroPath f x < t ↔ 0 < f t x := by
  constructor
  · intro h
    by_contra hle
    exact absurd (le_zeroPath (not_lt.mp hle)) (not_le.mpr h)
  · intro hpos
    -- `f · x` is already positive at a time `t' < t`, and stays so after it
    obtain ⟨t', ht'pos, ht't⟩ :=
      ((((hf.continuous_time x).continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
    refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_) (EReal.coe_lt_coe_iff.mpr ht't)
    refine EReal.coe_le_coe_iff.mpr (le_of_not_ge fun hts ↦ ?_)
    linarith [hf.mono x hts]

/-- `f t x ≤ 0` exactly when `t` is not past the zero path of `x`. -/
theorem le_zeroPath_iff (hf : TimeMonotone f) {x t : ℝ} :
    (t : EReal) ≤ zeroPath f x ↔ f t x ≤ 0 := by
  rw [← not_lt, zeroPath_lt_iff hf, not_lt]

/-- The zero path is upper semicontinuous. -/
theorem upperSemicontinuous_zeroPath (hf : TimeMonotone f) :
    UpperSemicontinuous (zeroPath f) := by
  intro x y hy
  obtain ⟨y', hy'₁, hy'₂⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hev : ∀ᶠ x' in 𝓝 x, 0 < f y' x' :=
    (hf.continuous_level y').continuousAt.eventually (lt_mem_nhds ((zeroPath_lt_iff hf).mp hy'₁))
  exact hev.mono fun x' hx' ↦ lt_trans ((zeroPath_lt_iff hf).mpr hx') hy'₂

/-- `f t x < 0` exactly when `t` is before the strict zero path of `x`. -/
theorem lt_strictZeroPath_iff (hf : TimeMonotone f) {x t : ℝ} :
    (t : EReal) < strictZeroPath f x ↔ f t x < 0 := by
  constructor
  · intro h
    obtain ⟨s, h⟩ := lt_iSup_iff.mp h
    obtain ⟨hs, hts⟩ := lt_iSup_iff.mp h
    exact (hf.mono x (EReal.coe_lt_coe_iff.mp hts).le).trans_lt hs
  · intro h
    have hev : ∀ᶠ s in 𝓝[>] t, f s x < 0 :=
      nhdsWithin_le_nhds ((hf.continuous_time x).continuousAt.eventually (gt_mem_nhds h))
    obtain ⟨s, hs, hts⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (EReal.coe_lt_coe_iff.mpr hts).trans_le
      (le_iSup₂ (f := fun (t : ℝ) (_ : f t x < 0) ↦ (t : EReal)) s hs)

end zeroPath

section essLimsup

/-- The essential upper limit is the larger of the two one-sided ones. -/
theorem essLimsup_eq_sup (ζ : ℝ → EReal) (x : ℝ) :
    essLimsup ζ x = limsup ζ (𝓝[<] x ⊓ ae volume) ⊔ limsup ζ (𝓝[>] x ⊓ ae volume) := by
  rw [essLimsup, ← nhdsLT_sup_nhdsGT, inf_sup_right, limsup_sup_filter]

/-- The essential upper limit of an upper semicontinuous function is at most its value. -/
theorem essLimsup_le_of_upperSemicontinuous {ζ : ℝ → EReal} (hζ : UpperSemicontinuous ζ)
    (x : ℝ) : essLimsup ζ x ≤ ζ x :=
  (limsup_le_limsup_of_le (inf_le_left.trans nhdsWithin_le_nhds)).trans (hζ.limsup_le x)

/-- **The chain**: the upper limit of the strict zero path is at most the essential upper limit of
the zero path, which is at most the zero path. For the first inequality, a level at which the field
is negative has an interval of them around it. -/
theorem limsup_le_essLimsup_le (hf : TimeMonotone f) (x : ℝ) :
    limsup (strictZeroPath f) (𝓝 x) ≤ essLimsup (zeroPath f) x ∧
      essLimsup (zeroPath f) x ≤ zeroPath f x := by
  refine ⟨le_of_forall_lt fun c hc ↦ ?_,
    essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x⟩
  obtain ⟨s, hcs, hs⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  refine hcs.trans_le (le_limsup_of_frequently_le fun hev ↦ ?_)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.mp hev
  obtain ⟨O, hO, hxO, hOU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨y, hy, hyO⟩ := ((frequently_lt_of_lt_limsup (h := hs)).and_eventually
    (hO.mem_nhds hxO)).exists
  have hpos := (hO.inter ((hf.continuous_level s).isOpen_preimage _ isOpen_Iio)).measure_pos volume
    ⟨y, hyO, (lt_strictZeroPath_iff hf).mp hy⟩
  refine hpos.ne' (measure_mono_null (t := {x} ∪ Vᶜ) (fun z hz ↦ ?_)
    (measure_union_null (measure_singleton x) (mem_ae_iff.mp hV)))
  refine or_iff_not_imp_left.mpr fun hne hzV ↦ ?_
  exact (show z ∈ {z | ¬ (s : EReal) ≤ zeroPath f z} from hUV ▸ ⟨hOU ⟨hz.1, hne⟩, hzV⟩)
    (le_zeroPath (le_of_lt hz.2))

end essLimsup

end TimeMonotoneODEs
