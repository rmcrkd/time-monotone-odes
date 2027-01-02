/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# When the two barriers agree

The solutions of the singular limit lie, in the limit, between the barrier and the strict barrier.
Under (Z) and (C), from a start where the field is positive or where a solution arrives from below,
the two agree, apart from the value at a jump (`strictBarrierEqRightLim_of_start`).

## Main definitions

* `StrictBarrierEqRightLim f τ ξ`: from the start on, the barriers agree.

## References

* `maths/3-singular-limit.md`
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

/-- The barriers agree: from the start on, the strict barrier is the right-continuous version of the
barrier. -/
def StrictBarrierEqRightLim (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ t ≥ τ, strictBarrier f ξ t = Function.rightLim (barrier f ξ) t

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- The barriers agree exactly when, for each level `y ≥ ξ` and each time `s ≥ τ` before its zero
path, the field is negative at the time `s` at some level from `ξ` to just above `y`. -/
theorem strictBarrierEqRightLim_iff (hf : TimeMonotone f) : StrictBarrierEqRightLim f τ ξ ↔
    ∀ y ≥ ξ, ∀ s ≥ τ, (s : EReal) < zeroPath f y → ∀ x > y, ∃ z ∈ Ico ξ x, f s z < 0 := by
  constructor
  · intro hB y hy s hs hsy x hx
    obtain ⟨t, hst, hty⟩ := EReal.lt_iff_exists_real_btwn.mp hsy
    have hlt : strictBarrier f ξ s < x := by
      rw [hB s hs]
      exact ((monotone_barrier hf).rightLim_le (EReal.coe_lt_coe_iff.mp hst)).trans_lt
        ((barrier_le hy ((le_zeroPath_iff hf).mp hty.le)).trans_lt (EReal.coe_lt_coe_iff.mpr hx))
    obtain ⟨u, hu⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨hξu, hneg⟩, hux⟩ := iInf_lt_iff.mp hu
    exact ⟨u, ⟨hξu, EReal.coe_lt_coe_iff.mp hux⟩, hneg⟩
  · refine fun h t ht ↦ le_antisymm ?_ (rightLim_barrier_le_strictBarrier hf t)
    refine EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ ?_
    obtain ⟨s, hs, hts⟩ := ((((monotone_barrier hf).tendsto_rightLim t).eventually_lt_const hx).and
      self_mem_nhdsWithin).exists
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hs
    obtain ⟨⟨hξy, hy0⟩, hyx⟩ := iInf_lt_iff.mp hy
    obtain ⟨z, hz, hneg⟩ := h y hξy t ht ((EReal.coe_lt_coe_iff.mpr hts).trans_le (le_zeroPath hy0))
      x (EReal.coe_lt_coe_iff.mp hyx)
    exact (strictBarrier_le hz.1 hneg).trans (EReal.coe_le_coe_iff.mpr hz.2.le)

/-- Under (Z) and (C), before the zero path of `y` the field is negative at levels arbitrarily close
to `y`. -/
theorem exists_neg_of_lt_zeroPath (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) {y s : ℝ} (hs : (s : EReal) < zeroPath f y) {a b : ℝ}
    (hy : y ∈ Ioo a b) : ∃ z ∈ Ioo a b, f s z < 0 := by
  rw [hZ y, hC y] at hs
  obtain ⟨z, hz, hzI⟩ := ((frequently_lt_of_lt_limsup (h := hs)).and_eventually
    (Ioo_mem_nhds hy.1 hy.2)).exists
  exact ⟨z, hzI, (lt_strictZeroPath_iff hf).mp hz⟩

/-- **Under (Z) and (C), the barriers agree**, from a start where the field is positive, or where a
solution arrives from below: at levels just below such a start, the field is not negative. -/
theorem strictBarrierEqRightLim_of_start (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (h : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) :
    StrictBarrierEqRightLim f τ ξ := by
  refine (strictBarrierEqRightLim_iff hf).mpr fun y hy s hs hsy x hx ↦ ?_
  obtain h | ⟨t₀, x₀, T, φ, hφ, hτ, hx₀, rfl⟩ := h
  · have hξy : ξ < y := hy.lt_of_ne fun e ↦
      ((le_zeroPath_iff hf).mp hsy.le).not_gt (e ▸ h.trans_le (hf.mono ξ hs))
    obtain ⟨z, hz, hneg⟩ := exists_neg_of_lt_zeroPath hf hZ hC hsy ⟨hξy, hx⟩
    exact ⟨z, ⟨hz.1.le, hz.2⟩, hneg⟩
  · obtain ⟨z, hz, hneg⟩ := exists_neg_of_lt_zeroPath hf hZ hC hsy ⟨hx₀.trans_le hy, hx⟩
    exact ⟨z, ⟨not_lt.mp fun hlt ↦ (hφ.nonneg_of_mem_Ioo hf hτ ⟨hz.1, hlt⟩ hs).not_gt hneg, hz.2⟩,
      hneg⟩

end TimeMonotoneODEs
