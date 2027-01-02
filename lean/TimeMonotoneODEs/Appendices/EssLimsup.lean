/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# The essential upper limit

(Z) says that the zero path equals its essential upper limit. This file says what the essential
upper limit of an upper semicontinuous function is.

## Main statements

* `isLeast_essLimsup`: the essential upper limit of an upper semicontinuous `ζ` is the smallest
  upper semicontinuous function that equals `ζ` at almost every level.
* `zeroPath_eq_essLimsup_iff`: (Z) at a level `x` says that at every time `s < ζ x`, the levels near
  `x` at which the field is not positive have positive measure.
* `eq_essLimsup_of_normal`: a normal upper semicontinuous function satisfies (Z).

## References

* `maths/appendices/b-ess-lim-sup.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {ζ ζ' : ℝ → EReal}

/-- A property holds for arbitrarily close `y ≠ x`, null sets ignored, exactly when it holds on a
set of positive measure in every neighbourhood of `x`. -/
theorem frequently_nhdsNE_inf_ae {p : ℝ → Prop} {x : ℝ} :
    (∃ᶠ y in 𝓝[≠] x ⊓ ae volume, p y) ↔ ∀ U ∈ 𝓝 x, volume (U ∩ {y | p y}) ≠ 0 := by
  constructor
  · intro h U hU h₀
    exact h (eventually_inf.mpr ⟨U, mem_nhdsWithin_of_mem_nhds hU, (U ∩ {y | p y})ᶜ,
      compl_mem_ae_iff.mpr h₀, fun y hy hp ↦ hy.2 ⟨hy.1, hp⟩⟩)
  · intro h hev
    obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.mp hev
    obtain ⟨U, hU, hxU, hUs⟩ := mem_nhdsWithin.mp hs
    refine h U (hU.mem_nhds hxU) (measure_mono_null (t := tᶜ ∪ {x}) ?_
      (measure_union_null (mem_ae_iff.mp ht) (measure_singleton x)))
    rintro y ⟨hyU, hp⟩
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl fun hyt ↦ hst y ⟨hUs ⟨hyU, hyx⟩, hyt⟩ hp

/-- **(Z) at a level, in terms of the field.** At every time `s` before `ζ x`, the levels near `x`
at which the field is not positive have positive measure. -/
theorem zeroPath_eq_essLimsup_iff {f : ℝ → ℝ → ℝ} (hf : TimeMonotone f) {x : ℝ} :
    zeroPath f x = essLimsup (zeroPath f) x ↔
      ∀ s : ℝ, (s : EReal) < zeroPath f x → ∀ U ∈ 𝓝 x, volume (U ∩ {y | f s y ≤ 0}) ≠ 0 := by
  constructor
  · intro h s hs
    refine frequently_nhdsNE_inf_ae.mp
      ((frequently_lt_of_lt_limsup (h := h ▸ hs)).mono fun y hy ↦ ?_)
    exact (le_zeroPath_iff hf).mp hy.le
  · intro h
    refine le_antisymm (le_of_forall_lt fun a ha ↦ ?_)
      (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x)
    obtain ⟨s, has, hs⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    exact has.trans_le (le_limsup_of_frequently_le
      ((frequently_nhdsNE_inf_ae.mpr (h s hs)).mono fun y hy ↦ le_zeroPath hy))

/-- A function is *normal* if it equals the upper envelope of its lower envelope. -/
def IsNormal (ζ : ℝ → EReal) : Prop := ∀ x, ζ x = limsup (fun y ↦ liminf ζ (𝓝 y)) (𝓝 x)

/-- The upper envelope of the lower envelope is at most the essential upper limit: the function is
close to it on open sets arbitrarily close to `x`. -/
theorem limsup_liminf_le_essLimsup (ζ : ℝ → EReal) (x : ℝ) :
    limsup (fun y ↦ liminf ζ (𝓝 y)) (𝓝 x) ≤ essLimsup ζ x := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨s, has, hs⟩ := exists_between ha
  refine has.trans_le (le_limsup_of_frequently_le (frequently_nhdsNE_inf_ae.mpr fun U hU h₀ ↦ ?_))
  obtain ⟨y, hy, hyU⟩ := ((frequently_lt_of_lt_limsup (h := hs)).and_eventually
    (eventually_mem_nhds_iff.mpr hU)).exists
  have hev : ∀ᶠ z in 𝓝 y, s ≤ ζ z := (eventually_lt_of_lt_liminf hy).mono fun z hz ↦ hz.le
  exact (volume.measure_pos_of_mem_nhds (inter_mem hyU hev)).ne' h₀

/-- A normal upper semicontinuous function equals its essential upper limit. -/
theorem eq_essLimsup_of_normal (hζ : UpperSemicontinuous ζ) (h : IsNormal ζ) (x : ℝ) :
    ζ x = essLimsup ζ x :=
  le_antisymm ((h x).le.trans (limsup_liminf_le_essLimsup ζ x))
    (essLimsup_le_of_upperSemicontinuous hζ x)

/-- The essential upper limit does not change if the function changes on a null set. -/
theorem essLimsup_congr_ae (h : ζ =ᵐ[volume] ζ') : essLimsup ζ = essLimsup ζ' :=
  funext fun _ ↦ limsup_congr (h.filter_mono inf_le_right)

/-- If the essential upper limit at `x` is below `c`, the function is below `c` at almost every
level of an open set around `x`. -/
theorem exists_isOpen_ae_lt {x : ℝ} {c : EReal} (h : essLimsup ζ x < c) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y, y ∈ U → ζ y < c := by
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.mp (eventually_lt_of_limsup_lt h)
  obtain ⟨U, hU, hxU, hUs⟩ := mem_nhdsWithin.mp hs
  refine ⟨U, hU, hxU, ?_⟩
  filter_upwards [ht, Measure.ae_ne volume x] with y hyt hyx hyU
  exact hst y ⟨hUs ⟨hyU, hyx⟩, hyt⟩

/-- The essential upper limit is upper semicontinuous. -/
theorem upperSemicontinuous_essLimsup (ζ : ℝ → EReal) : UpperSemicontinuous (essLimsup ζ) := by
  intro x c hc
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  obtain ⟨U, hU, hxU, hae⟩ := exists_isOpen_ae_lt hd
  filter_upwards [hU.mem_nhds hxU] with z hz
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hdc
  exact eventually_inf.mpr ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz), _, hae,
    fun y hy ↦ (hy.2 hy.1).le⟩

/-- An upper semicontinuous function equals its essential upper limit at almost every level. -/
theorem essLimsup_ae_eq (hζ : UpperSemicontinuous ζ) : essLimsup ζ =ᵐ[volume] ζ := by
  -- for each rational `q`, the levels with `essLimsup ζ x < q ≤ ζ x` form a null set
  have hnull (q : ℚ) :
      volume {x | essLimsup ζ x < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) ≤ ζ x} = 0 := by
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    obtain ⟨U, hU, hxU, hae⟩ := exists_isOpen_ae_lt hx.1
    refine ⟨U ∩ {x | essLimsup ζ x < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) ≤ ζ x},
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun y hy ↦ ?_) (mem_ae_iff.mp hae)
    exact fun hyU : y ∈ U → ζ y < ((q : ℝ) : EReal) ↦ (hyU hy.1).not_ge hy.2.2
  filter_upwards [ae_all_iff.mpr fun q ↦ measure_eq_zero_iff_ae_notMem.mp (hnull q)] with x hx
  refine le_antisymm (essLimsup_le_of_upperSemicontinuous hζ x) (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨q, hq, hqζ⟩ := EReal.lt_iff_exists_rat_btwn.mp hlt
  exact hx q ⟨hq, hqζ.le⟩

/-- **The essential upper limit** of an upper semicontinuous `ζ` is the smallest upper
semicontinuous function that equals `ζ` at almost every level. -/
theorem isLeast_essLimsup (hζ : UpperSemicontinuous ζ) :
    IsLeast {h | UpperSemicontinuous h ∧ h =ᵐ[volume] ζ} (essLimsup ζ) :=
  ⟨⟨upperSemicontinuous_essLimsup ζ, essLimsup_ae_eq hζ⟩, fun _ h x ↦
    essLimsup_congr_ae h.2 ▸ essLimsup_le_of_upperSemicontinuous h.1 x⟩

end TimeMonotoneODEs
