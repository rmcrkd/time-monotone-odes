/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.Monotone
public import TimeMonotoneODEs.Appendices.Starts

/-!
# How (Z) and (C) are related

(Z) is about the zero path alone, at every level. (C) is about the sign of the field at the barrier
of one start. Both imply the condition (M) at that start: over the levels from the start up to `x`,
the supremum of the zero path is its essential supremum, if it is later than `τ`. And (M) is enough
for uniqueness.

## Main definitions

* `SupEqEssSup f τ ξ`: the condition (M).

## Main statements

* `uniqueness_of_supEqEssSup`: (M) gives uniqueness.
* `ZeroPathEqEssLimsup.supEqEssSup`, `StrictBarrierEqRightLim.supEqEssSup`: (Z) gives (M), and (C)
  gives (M).
* `zeroPathEqEssLimsup_iff_supEqEssSup`: (Z) is (M) from every start where the field is positive.
  So (C) from every such start gives (Z) (`zeroPathEqEssLimsup_of_strictBarrier`).
* `exists_strictBarrier_not_zeroPathEqEssLimsup`: (C) from one start does not give (Z).

That (M) is sharp is `sharpness_of_not_supEqEssSup`, in `Appendices/Sharpness.lean`.

## References

* `maths/appendices/i-conditions.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

/-- (M): for every level `x > ξ`, if the supremum of the zero path over `[ξ, x)` is later than `τ`,
it is the essential supremum. -/
def SupEqEssSup (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x > ξ, (τ : EReal) < ⨆ y ∈ Ico ξ x, zeroPath f y →
    ⨆ y ∈ Ico ξ x, zeroPath f y = essSup (zeroPath f) (volume.restrict (Ico ξ x))

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- (M) in terms of the field: if a level `y ≥ ξ` is blocked until after the time `s ≥ τ`, then the
levels that are blocked at the time `s` have positive measure in `(ξ, x)`, for every `x > y`. -/
theorem supEqEssSup_iff (hf : TimeMonotone f) : SupEqEssSup f τ ξ ↔
    ∀ y ≥ ξ, ∀ s ≥ τ, (s : EReal) < zeroPath f y → ∀ x > y,
      0 < volume {z | z ∈ Ioo ξ x ∧ f s z ≤ 0} := by
  constructor
  · intro h y hy s hs hsy x hx
    have hlt : (s : EReal) < ⨆ z ∈ Ico ξ x, zeroPath f z :=
      hsy.trans_le (le_iSup₂ (f := fun z _ ↦ zeroPath f z) y ⟨hy, hx⟩)
    rw [h x (hy.trans_lt hx) ((EReal.coe_le_coe_iff.mpr hs).trans_lt hlt)] at hlt
    refine pos_iff_ne_zero.mpr fun h₀ ↦ hlt.not_ge (essSup_le_of_ae_le _ ?_)
    rw [EventuallyLE, ← restrict_Ioo_eq_restrict_Ico, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀] with z hz hzI
    exact ((zeroPath_lt_iff hf).mpr (not_le.mp fun hle ↦ hz ⟨hzI, hle⟩)).le
  · intro h x hx hτ
    refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) ?_
    · obtain ⟨s, hcs, hs⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hc hτ)
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp hs
      obtain ⟨hyI, hsy⟩ := lt_iSup_iff.mp hy
      refine ((le_max_left _ _).trans_lt hcs).trans_le (not_lt.mp fun hlt ↦ ?_)
      refine (h y hyI.1 s (EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hcs.le)) hsy x
        hyI.2).ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
      have := ae_lt_of_essSup_lt hlt
      rw [ae_restrict_iff' measurableSet_Ico] at this
      filter_upwards [this] with z hz hzI
      exact hzI.2.not_gt ((zeroPath_lt_iff hf).mp (hz (Ioo_subset_Ico_self hzI.1)))
    · refine essSup_le_of_ae_le _ ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ico]
      exact ae_of_all _ fun z hz ↦ le_iSup₂ (f := fun z _ ↦ zeroPath f z) z hz

/-- **(M) gives uniqueness**, from a start where the field is positive, or where a solution arrives
from below. -/
theorem uniqueness_of_supEqEssSup (hf : TimeMonotone f) (hM : SupEqEssSup f τ ξ)
    (h : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) : UniqueFrom f τ ξ := by
  have hW {T : ℝ} {φ : ℝ → ℝ} (hφ : IsSolution f τ ξ T φ) : WithinBounds f τ ξ T φ := by
    refine fun t ht ↦ ⟨h.elim (fun h ↦ hφ.ge_start_of_pos hf h ht) fun h ↦
      hφ.init.symm.trans_le <| hφ.monotoneOn_of_arrives hf h ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1,
      coe_le_barrier_iff.mpr fun y hy ↦ not_lt.mp fun hlt ↦ ?_⟩
    -- above a blocked level `y`, the solution has passed almost only open levels
    obtain ⟨m, hm, hym, hnull⟩ := hφ.exists_volume_nonpos_levels hf ht hy.1 hlt
    exact ((supEqEssSup_iff hf).mp hM y hy.1 m hm.1.le
      ((EReal.coe_lt_coe_iff.mpr hm.2).trans_le ((le_zeroPath_iff hf).mpr hy.2)) _ hym).ne' hnull
  exact fun T₁ T₂ φ₁ φ₂ h₁ h₂ ↦ eqOn_of_withinBounds hf
    (h.elim le_of_lt fun h ↦ (positiveBelowStart_of_arrives hf h).nonneg hf) h₁ (hW h₁) h₂ (hW h₂)

/-- **(Z) gives (M)** from every start where the field is positive, or where a solution arrives from
below. -/
theorem ZeroPathEqEssLimsup.supEqEssSup (hZ : ZeroPathEqEssLimsup f) (hf : TimeMonotone f)
    (h : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) : SupEqEssSup f τ ξ := by
  refine (supEqEssSup_iff hf).mpr fun y hy s hs hsy x hx ↦ ?_
  rcases hy.eq_or_lt with rfl | hξy
  · have hP : BlockedBelowAbove f τ ξ := h.elim (.of_pos hf) fun h ↦
      (positiveBelowStart_of_arrives hf h).blockedBelowAbove hf (hZ ξ)
    simpa using hP.blocked_above ((EReal.coe_le_coe_iff.mpr hs).trans_lt hsy) s hsy (x - ξ)
      (sub_pos.mpr hx)
  · obtain ⟨t, hst, hty⟩ := EReal.lt_iff_exists_real_btwn.mp hsy
    refine (volume_pos_of_eq_essLimsup hf (hZ y) (EReal.coe_lt_coe_iff.mp hst)
      ((le_zeroPath_iff hf).mp hty.le) (lt_min (sub_pos.mpr hξy) (sub_pos.mpr hx))).trans_le
      (measure_mono fun z hz ↦ ⟨⟨?_, ?_⟩, hz.2⟩)
    · linarith [hz.1.1, min_le_left (y - ξ) (x - y)]
    · linarith [hz.1.2, min_le_right (y - ξ) (x - y)]

/-- **(C) gives (M)**, from every start: where the field is negative at one level, it is negative at
all levels near it. -/
theorem StrictBarrierEqRightLim.supEqEssSup (hC : StrictBarrierEqRightLim f τ ξ)
    (hf : TimeMonotone f) : SupEqEssSup f τ ξ := by
  refine (supEqEssSup_iff hf).mpr fun y hy s hs hsy x hx ↦ ?_
  obtain ⟨t, hst, hty⟩ := EReal.lt_iff_exists_real_btwn.mp hsy
  have hlt : strictBarrier f ξ s < x := by
    rw [hC s hs]
    exact ((monotone_barrier hf).rightLim_le (EReal.coe_lt_coe_iff.mp hst)).trans_lt
      ((barrier_le hy ((le_zeroPath_iff hf).mp hty.le)).trans_lt (EReal.coe_lt_coe_iff.mpr hx))
  obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨hξu, hneg⟩, hux⟩ := iInf_lt_iff.mp hu
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| nhdsWithin_le_nhds <|
    inter_mem ((hf.continuous_level s).continuousAt.eventually (gt_mem_nhds hneg))
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hux))
  refine (show 0 < volume (Ioo u v) by simpa using hv).trans_le (measure_mono fun z hz ↦ ?_)
  exact ⟨⟨hξu.trans_lt hz.1, (hsub hz).2⟩, (hsub hz).1.le⟩

/-- **(C) gives uniqueness**, from a start where the field is positive, or where a solution arrives
from below. -/
theorem uniqueness_of_strictBarrier (hf : TimeMonotone f) (hC : StrictBarrierEqRightLim f τ ξ)
    (h : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) : UniqueFrom f τ ξ :=
  uniqueness_of_supEqEssSup hf (hC.supEqEssSup hf) h

/-- Where (Z) fails at a level `x`, (M) fails from some start below `x` where the field is
positive. -/
theorem exists_not_supEqEssSup (hf : TimeMonotone f) {x : ℝ}
    (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ τ, ∃ ξ < x, 0 < f τ ξ ∧ ¬ SupEqEssSup f τ ξ := by
  have hlt : essLimsup (zeroPath f) x < zeroPath f x :=
    (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x).lt_of_ne hx.symm
  obtain ⟨τ, hτ, hτx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  -- near `x`, almost every level is open at the time `τ`
  have hev : ∀ᶠ y in 𝓝[≠] x ⊓ ae volume, 0 < f τ y :=
    (eventually_lt_of_limsup_lt hτ).mono fun y hy ↦ (zeroPath_lt_iff hf).mp hy
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.mp hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  have hnull : volume {y | y ∈ Ioo (x - ε) (x + ε) ∧ f τ y ≤ 0} = 0 := by
    refine measure_mono_null (t := {x} ∪ Vᶜ) (fun y hy ↦ or_iff_not_imp_left.mpr fun hyx hyV ↦ ?_)
      (measure_union_null (measure_singleton x) (mem_ae_iff.mp hV))
    have hyU : y ∈ U := hball ⟨by rw [Real.ball_eq_Ioo]; exact hy.1, hyx⟩
    exact hy.2.not_gt (show y ∈ {y | 0 < f τ y} from hUV ▸ ⟨hyU, hyV⟩)
  obtain ⟨ξ, hξ, hpos⟩ : ∃ ξ ∈ Ioo (x - ε) x, 0 < f τ ξ := by
    by_contra! hcon
    refine (show volume (Ioo (x - ε) x) ≠ 0 by simpa using hε) (measure_mono_null ?_ hnull)
    exact fun y hy ↦ ⟨⟨hy.1, hy.2.trans (lt_add_of_pos_right x hε)⟩, hcon y hy⟩
  refine ⟨τ, ξ, hξ.2, hpos, fun hM ↦ ((supEqEssSup_iff hf).mp hM x hξ.2.le τ le_rfl hτx (x + ε)
    (lt_add_of_pos_right x hε)).ne' (measure_mono_null (fun y hy ↦ ?_) hnull)⟩
  exact ⟨⟨hξ.1.trans hy.1.1, hy.1.2⟩, hy.2⟩

/-- **(Z) is (M) from every start** where the field is positive. -/
theorem zeroPathEqEssLimsup_iff_supEqEssSup (hf : TimeMonotone f) :
    ZeroPathEqEssLimsup f ↔ ∀ τ ξ, 0 < f τ ξ → SupEqEssSup f τ ξ := by
  refine ⟨fun hZ τ ξ h ↦ hZ.supEqEssSup hf (.inl h), fun h x ↦ ?_⟩
  by_contra hx
  obtain ⟨τ, ξ, -, hpos, hM⟩ := exists_not_supEqEssSup hf hx
  exact hM (h τ ξ hpos)

/-- (C) from every start where the field is positive gives (Z). -/
theorem zeroPathEqEssLimsup_of_strictBarrier (hf : TimeMonotone f)
    (hC : ∀ τ ξ, 0 < f τ ξ → StrictBarrierEqRightLim f τ ξ) : ZeroPathEqEssLimsup f :=
  (zeroPathEqEssLimsup_iff_supEqEssSup hf).mpr fun τ ξ h ↦ (hC τ ξ h).supEqEssSup hf

/-- (C) from one start does not give (Z). For the field `max t |x|`, the level `0` is blocked until
the time `0`, and every other level is always open; the barrier from `(0, 1)` is infinite. -/
theorem exists_strictBarrier_not_zeroPathEqEssLimsup : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    0 < f 0 1 ∧ StrictBarrierEqRightLim f 0 1 ∧ ¬ ZeroPathEqEssLimsup f := by
  have hf : TimeMonotone fun t x ↦ max t |x| :=
    ⟨by unfold Function.uncurry; fun_prop, fun s t hst x ↦ max_le_max_right _ hst⟩
  have hpos {t x : ℝ} (hx : x ≠ 0) : 0 < max t |x| := lt_max_of_lt_right (abs_pos.mpr hx)
  refine ⟨_, hf, hpos one_ne_zero, fun t _ ↦ ?_, fun hZ ↦ ?_⟩
  · have hb : barrier (fun t x ↦ max t |x|) 1 = fun _ ↦ ⊤ := funext fun t ↦
      iInf₂_eq_top.mpr fun x hx ↦ absurd hx.2 (hpos (by linarith [hx.1])).not_ge
    rw [hb, (continuous_const.continuousAt.continuousWithinAt.rightLim_eq)]
    exact iInf₂_eq_top.mpr fun x hx ↦ absurd hx.2 (hpos (by linarith [hx.1])).le.not_gt
  · refine (volume_pos_of_eq_essLimsup hf (hZ 0) (s := -1) (t := 0) (by norm_num) (by simp)
      one_pos).ne' (measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : ℝ)))
    exact not_not.mp fun hy₀ ↦ hy.2.not_gt (hpos hy₀)

end TimeMonotoneODEs
