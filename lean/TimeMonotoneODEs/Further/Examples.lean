/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# Examples

## Main statements

* `not_uniqueFrom_of_not_monotone`: Result 1 needs (N). A positive continuous field that is not
  monotone in time can have two solutions from one start.
* `not_uniqueFrom_pathField`: in the motivating example with zero initial variance, some path `w`
  gives two solutions, and one of them falls below the start.
* `exists_not_strictBarrierEqRightLim`, `exists_not_tendsto_zeroPath`: two conditions for the
  singular limit, (C) and the convergence of the zero paths, are independent. A fixed field, whose
  zero path does not move, can fail (C); and under (C), the zero paths need not converge.

## References

* `maths/d-examples.md`
* `maths/4-motivating-example.md`, a start with zero variance
* `maths/3-singular-limit.md`, the remark on the convergence of the zero paths
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

/-- Without (N): the field `1 + √|x - t|` is continuous and positive, so (Z) holds, but
`t` and `t + t ^ 2 / 4` both solve the equation from `(0, 0)`. -/
theorem not_uniqueFrom_of_not_monotone : ∃ f : ℝ → ℝ → ℝ, Continuous (uncurry f) ∧
    (∀ t x, 0 < f t x) ∧ (∀ x, zeroPath f x = essLimsup (zeroPath f) x) ∧
      ¬ UniqueFrom f 0 0 := by
  have hpos : ∀ t x : ℝ, 0 < 1 + √|x - t| := fun t x ↦ by positivity
  refine ⟨fun t x ↦ 1 + √|x - t|, by unfold uncurry; fun_prop, hpos, fun x ↦ ?_, fun h ↦ ?_⟩
  · -- the zero path is `-∞` at every level
    have : zeroPath (fun t x ↦ 1 + √|x - t|) = fun _ ↦ ⊥ := by
      ext x
      simp [zeroPath, (hpos _ x).not_ge]
    rw [this]
    exact limsup_const_bot.symm
  have h₁ : IsSolution (fun t x ↦ 1 + √|x - t|) 0 0 2 fun t ↦ t :=
    ⟨rfl, fun t _ ↦ by simpa using! hasDerivWithinAt_id t _⟩
  have h₂ : IsSolution (fun t x ↦ 1 + √|x - t|) 0 0 2 fun t ↦ t + t ^ 2 / 4 := by
    refine ⟨by simp, fun t ht ↦ ?_⟩
    have hroot : √|t + t ^ 2 / 4 - t| = t / 2 := by
      rw [show t + t ^ 2 / 4 - t = (t / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq (by linarith [ht.1])]
    have hd := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 4)
    simp only [hroot]
    convert! hd.hasDerivWithinAt using 1
    simp only [id]
    ring
  have := h h₁ h₂ (show (1 : ℝ) ∈ Ico 0 (min 2 2) by norm_num)
  norm_num at this

/-- The motivating example with zero initial variance: for some continuous path `w`, both
`κ θ t² / 2` and `-κ θ t²` are solutions from `(0, 0)`. The second one falls, with a negative
variance. -/
theorem not_uniqueFrom_pathField {κ θ σ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ w 0 = 0 ∧
      ¬ UniqueFrom (fun t x ↦ κ * (θ * t - x) + σ * w x) 0 0 := by
  have hκθ := mul_pos hκ hθ
  refine ⟨fun x ↦ (κ * x - 3 * √(-(κ * θ * x))) / σ, by fun_prop, by simp, fun h ↦ ?_⟩
  have hf : (fun t x ↦ κ * (θ * t - x) + σ * ((κ * x - 3 * √(-(κ * θ * x))) / σ)) =
      fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x)) := by
    ext t x
    field_simp
    ring
  rw [hf] at h
  have h₁ : IsSolution (fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x))) 0 0 2
      fun t ↦ κ * θ / 2 * t ^ 2 := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    have hroot : √(-(κ * θ * (κ * θ / 2 * t ^ 2))) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (by positivity))
    have hd := ((hasDerivAt_pow 2 t).const_mul (κ * θ / 2)).hasDerivWithinAt (s := Ico 0 2)
    simp only [hroot]
    convert! hd using 1
    norm_num
    ring
  have h₂ : IsSolution (fun t x ↦ κ * θ * t - 3 * √(-(κ * θ * x))) 0 0 2
      fun t ↦ -(κ * θ) * t ^ 2 := by
    refine ⟨by simp, fun t ht ↦ ?_⟩
    have hroot : √(-(κ * θ * (-(κ * θ) * t ^ 2))) = κ * θ * t := by
      rw [show -(κ * θ * (-(κ * θ) * t ^ 2)) = (κ * θ * t) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hκθ.le ht.1)]
    have hd := ((hasDerivAt_pow 2 t).const_mul (-(κ * θ))).hasDerivWithinAt (s := Ico 0 2)
    simp only [hroot]
    convert! hd using 1
    norm_num
    ring
  have := h h₁ h₂ (show (1 : ℝ) ∈ Ico 0 (min 2 2) by norm_num)
  norm_num at this
  linarith

/-- A field that touches zero at the level `1` and changes sign at the level `2`, at all times. Its
barrier from `(0, 0)` is `1` and its strict barrier is `2`, so (C) fails. -/
theorem exists_not_strictBarrierEqRightLim : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧ 0 < f 0 0 ∧
    ¬ StrictBarrierEqRightLim f 0 0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun _ x ↦ (x - 1) ^ 2 * (2 - x) := ⟨_, rfl⟩
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun _ _ _ _ ↦ le_rfl⟩
  refine ⟨f, hfm, by simp [hf], fun h ↦ ?_⟩
  have h₁ : rightLim (barrier f 0) 0 ≤ ((1 : ℝ) : EReal) :=
    ((monotone_barrier hfm).rightLim_le zero_lt_one).trans
      (barrier_le zero_le_one (by simp [hf]))
  have h₂ : ((2 : ℝ) : EReal) ≤ strictBarrier f 0 0 := by
    refine le_sInf ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (le_of_not_ge fun hx2 ↦ hx.not_ge ?_)
    rw [hf]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have h₃ := (h₂.trans_eq (h 0 le_rfl)).trans h₁
  linarith [EReal.coe_le_coe_iff.mp h₃]

/-- The fields `1 - x + ε` tend to `1 - x`, which satisfies (C) from `(0, 0)`. At the level `1`, the
zero path of the limit is `+∞`, and those of the fields are `-∞`. -/
theorem exists_not_tendsto_zeroPath : ∃ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ), TimeMonotone f ∧
    (∀ ε, TimeMonotone (g ε)) ∧
      TendstoLocallyUniformly (fun ε ↦ uncurry (g ε)) (uncurry f) (𝓝[>] 0) ∧
      StrictBarrierEqRightLim f 0 0 ∧
        ¬ Tendsto (fun ε ↦ zeroPath (g ε) 1) (𝓝[>] 0) (𝓝 (zeroPath f 1)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℝ → ℝ, ∀ ε t x, g ε t x = 1 - x + ε := ⟨_, fun _ _ _ ↦ rfl⟩
  have hgm : ∀ ε, TimeMonotone (g ε) := fun ε ↦ by
    refine ⟨?_, fun _ _ _ x ↦ by simp [hg]⟩
    have : uncurry (g ε) = fun p : ℝ × ℝ ↦ 1 - p.2 + ε := funext fun p ↦ hg _ _ _
    rw [this]
    fun_prop
  refine ⟨g 0, g, hgm 0, hgm, ?_, fun t _ ↦ ?_, fun h ↦ ?_⟩
  · refine (Metric.tendstoUniformly_iff.mpr fun δ hδ ↦ ?_).tendstoLocallyUniformly
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p
    simpa [uncurry, hg, Real.dist_eq, abs_of_pos hε.1] using hε.2
  · refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (rightLim_barrier_le_strictBarrier (hgm 0) t)
    have h₁ : ((1 : ℝ) : EReal) ≤ rightLim (barrier (g 0) 0) t :=
      (coe_le_barrier_iff.mpr fun y hy ↦ by linarith [hy.2, hg 0 t y]).trans
        ((monotone_barrier (hgm 0)).le_rightLim le_rfl)
    obtain ⟨x, hx, hxc⟩ := EReal.lt_iff_exists_real_btwn.mp (h₁.trans_lt hc)
    have hx1 := EReal.coe_lt_coe_iff.mp hx
    exact lt_of_le_of_lt (sInf_le ⟨x, ⟨by linarith, by rw [hg]; linarith⟩, rfl⟩) hxc
  · have h₁ : zeroPath (g 0) 1 = ⊤ :=
      EReal.eq_top_iff_forall_lt _ |>.mpr fun y ↦ (EReal.coe_lt_coe_iff.mpr (lt_add_one y)).trans_le
        (le_zeroPath (by simp [hg]))
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zeroPath (g ε) 1 = ⊥ :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by simp [zeroPath, hg, hε.not_ge]
    exact bot_ne_top ((tendsto_nhds_unique (tendsto_const_nhds.congr'
      (h₂.mono fun _ h ↦ h.symm)) h).trans h₁)

end TimeMonotoneODEs
