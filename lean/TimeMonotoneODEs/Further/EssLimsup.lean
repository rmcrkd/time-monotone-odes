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

## References

* `maths/b-ess-lim-sup.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {ζ ζ' : ℝ → EReal}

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
