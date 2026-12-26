/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.LimitSharpness
public import TimeMonotoneODEs.Further.LimitZeroPath

/-!
# Examples for Result 2

## Main statements

* `exists_two_limits`: without (C), the limit depends on how the fields move.
* `exists_two_limits_at_jump`: so it does at a time at which the barrier jumps, also with (C).
* `exists_hausdorffEDist_eq_top`: the graphs of the solutions can be at infinite Hausdorff distance
  from the completed graph of the barrier, although they converge in Attouch–Wets distance.
* `exists_not_strictBarrierEqRightLim`, `exists_not_tendsto_zeroPath`: two conditions for the
  singular limit, (C) and the convergence of the zero paths, are independent. A fixed field, whose
  zero path does not move, can fail (C); and under (C), the zero paths need not converge.

## References

* `maths/3-singular-limit.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

/-- If the solutions tend to be above every `x < L`, and `L` is at least the strict barrier, they
tend to `L`. -/
theorem SingularFamily.tendsto_of_eventually_lt {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ → EReal} {τ ξ t L : ℝ} (h : SingularFamily f τ ξ g φ) (ht : τ < t)
    (hL : strictBarrier f ξ t ≤ L) (hlt : ∀ x < L, ∀ᶠ ε in 𝓝[>] 0, (x : EReal) < φ ε t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (L : EReal)) := by
  refine tendsto_of_le_liminf_of_limsup_le (le_of_forall_lt fun a ha ↦ ?_)
    ((singularLimit_bounds h ht).2.trans hL)
  obtain ⟨x, hax, hx⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  exact hax.trans_le (le_liminf_of_le
    (h := (hlt x (EReal.coe_lt_coe_iff.mp hx)).mono fun ε hε ↦ hε.le))

/-- The field `(x - 1)² (2 - x)` touches zero at the level `1`. From `(0, 0)`, its solutions tend to
`1`, but those of the fields `(x - 1)² (2 - x) + √ε` tend to `2`. -/
theorem exists_two_limits : ∃ (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ → EReal), 0 < f 0 0 ∧
    SingularFamily f 0 0 (fun _ ↦ f) φ ∧ SingularFamily f 0 0 (fun ε t x ↦ f t x + √ε) ψ ∧
      ∀ t > 0, Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 ((1 : ℝ) : EReal)) ∧
        Tendsto (fun ε ↦ ψ ε t) (𝓝[>] 0) (𝓝 ((2 : ℝ) : EReal)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun _ x ↦ (x - 1) ^ 2 * (2 - x) := ⟨_, rfl⟩
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun _ _ _ _ ↦ le_rfl⟩
  have h₀ : 0 < f 0 0 := by simp [hf]
  obtain ⟨φ, hφ⟩ := exists_singularFamily_add_const hfm h₀.le (c := fun _ ↦ 0) tendsto_const_nhds
    fun _ _ ↦ le_rfl
  simp only [add_zero] at hφ
  obtain ⟨ψ, hψ⟩ := exists_singularFamily_add_const hfm h₀.le (c := fun ε ↦ √ε)
    (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    fun ε _ ↦ Real.sqrt_nonneg ε
  refine ⟨f, φ, ψ, h₀, hφ, hψ, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hb : barrier f 0 t = ((1 : ℝ) : EReal) := by
      refine le_antisymm (barrier_le zero_le_one (by simp [hf])) (coe_le_barrier_iff.mpr ?_)
      rintro y ⟨-, hy⟩
      by_contra! hy1
      have h₁ : 0 < (y - 1) ^ 2 := by nlinarith
      rw [hf] at hy
      exact (mul_pos h₁ (by linarith : 0 < 2 - y)).not_ge hy
    exact hb ▸ singularLimit_tendsto_of_fixed hφ ht
  · refine hψ.tendsto_of_eventually_lt ht (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_)
      fun x hx ↦ ?_
    · have hz2 := EReal.coe_lt_coe_iff.mp hz
      refine sInf_le ⟨z, ⟨by linarith, ?_⟩, rfl⟩
      rw [hf]
      exact mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
    · have hsmall : Tendsto (fun ε : ℝ ↦ √ε * (x - 0)) (𝓝[>] 0) (𝓝 (√0 * (x - 0))) :=
        (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
      rw [Real.sqrt_zero, zero_mul] at hsmall
      filter_upwards [hsmall.eventually (gt_mem_nhds ht), self_mem_nhdsWithin] with ε hεt hε
      replace hε : 0 < ε := hε
      by_contra hcon
      have hspeed := hψ.mul_sub_le (c := √ε) hε le_rfl ht (fun y hy ↦ ?_) (not_lt.mp hcon)
      · have := mul_lt_mul_of_pos_left hεt (Real.sqrt_pos.mpr hε)
        rw [← mul_assoc, Real.mul_self_sqrt hε.le] at this
        linarith
      · have : 0 ≤ f 0 y := hf ▸ mul_nonneg (sq_nonneg _) (by linarith [hy.2])
        linarith

/-- The field `t - ζ x`, where `ζ` rises to `1` at the level `1`, falls, and is `1` again at the
level `2`. It is strictly increasing in time, so (C) holds, and its barrier from `(0, -1)` jumps
from `1` to `2` at the time `1`. At this time its solutions tend to `1`, but those of the fields
`t - ζ x + ε ^ (1 / 3)` tend to `2`. -/
theorem exists_two_limits_at_jump : ∃ (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ → EReal), StrictInTime f ∧
    0 < f 0 (-1) ∧ SingularFamily f 0 (-1) (fun _ ↦ f) φ ∧
      SingularFamily f 0 (-1) (fun ε t x ↦ f t x + ε ^ (1 / 3 : ℝ)) ψ ∧
      Tendsto (fun ε ↦ φ ε 1) (𝓝[>] 0) (𝓝 ((1 : ℝ) : EReal)) ∧
        Tendsto (fun ε ↦ ψ ε 1) (𝓝[>] 0) (𝓝 ((2 : ℝ) : EReal)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ t - min x (max (2 - x) (x - 1)) := ⟨_, rfl⟩
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ by
    simpa using hst⟩
  have hfs : StrictInTime f := fun x s t hst ↦ by simpa [hf] using hst
  have h₀ : 0 < f 0 (-1) := by norm_num [hf]
  -- the field at the levels up to `2`
  have hle {t y : ℝ} (hy : y ≤ 2) : t - 1 ≤ f t y := by
    have : min y (max (2 - y) (y - 1)) ≤ 1 := by
      rcases le_total y 1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))
    rw [hf]
    linarith
  obtain ⟨φ, hφ⟩ := exists_singularFamily_add_const hfm h₀.le (c := fun _ ↦ 0) tendsto_const_nhds
    fun _ _ ↦ le_rfl
  simp only [add_zero] at hφ
  have hroot : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨ψ, hψ⟩ := exists_singularFamily_add_const hfm h₀.le hroot
    fun ε hε ↦ Real.rpow_nonneg (le_of_lt hε) _
  refine ⟨f, φ, ψ, hfs, h₀, hφ, hψ, ?_, ?_⟩
  · have hb : barrier f (-1) 1 = ((1 : ℝ) : EReal) := by
      refine le_antisymm (barrier_le (by norm_num) (by norm_num [hf])) (coe_le_barrier_iff.mpr ?_)
      rintro y ⟨-, hy⟩
      rw [hf] at hy
      linarith [min_le_left y (max (2 - y) (y - 1))]
    exact hb ▸ singularLimit_tendsto_of_fixed hφ one_pos
  · refine hψ.tendsto_of_eventually_lt one_pos (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_)
      fun x hx ↦ ?_
    · have hz2 := EReal.coe_lt_coe_iff.mp hz
      refine sInf_le ⟨z, ⟨by linarith, ?_⟩, rfl⟩
      have : 1 < min z (max (2 - z) (z - 1)) :=
        lt_min (by linarith) ((by linarith : 1 < z - 1).trans_le (le_max_right _ _))
      rw [hf]
      linarith
    · filter_upwards [hroot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
        self_mem_nhdsWithin] with ε hr12 hε
      replace hε : 0 < ε := hε
      obtain ⟨r, hr⟩ : ∃ r, r = ε ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hε _
      have hr3 : r ^ 3 = ε := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        norm_num
      rw [← hr] at hr12
      -- after the time `1 - r / 2`, the field is at least `r / 2` up to the level `2`
      by_contra hcon
      have hspeed := hψ.mul_sub_le (c := r / 2) (s := 1 - r / 2) (x := x) hε (by linarith)
        (by linarith) (fun y hy ↦ ?_) (not_lt.mp hcon)
      · rw [← hr3] at hspeed
        have h₁ : r ^ 3 * (x - -1) ≤ r ^ 3 * 3 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h₂ : r ^ 2 * r < r ^ 2 * (1 / 12) := mul_lt_mul_of_pos_left hr12 (by positivity)
        nlinarith
      · have := hle (t := 1 - r / 2) (hy.2.trans hx.le)
        rw [← hr]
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

/-- For the fields `(1 + ε) t - x` from `(0, 0)`, the barrier of the limit is `t`, and the solutions
are `(1 + ε) (t - ε + ε exp (-t / ε))`. The difference is unbounded in time, so the Hausdorff
distance between the graphs is infinite for every `ε > 0`. -/
theorem exists_hausdorffEDist_eq_top : ∃ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → EReal),
    StrictInTime f ∧ SingularFamily f 0 0 g φ ∧
      ∀ ε > 0, Metric.hausdorffEDist (graph (φ ε) 0) (completedGraph (barrier f 0) 0 0) = ⊤ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ → ℝ, ∀ ε t, ψ ε t = (1 + ε) * (t - ε + ε * Real.exp (-t / ε)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hd {ε : ℝ} (hε : 0 < ε) (t : ℝ) : HasDerivAt (ψ ε) (((1 + ε) * t - ψ ε t) / ε) t := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / ε)) (Real.exp (-t / ε) * (-1 / ε)) t :=
      ((hasDerivAt_id t).neg.div_const ε).exp
    have h₂ := (((hasDerivAt_id t).sub_const ε).add (h₁.const_mul ε)).const_mul (1 + ε)
    rw [funext (hψ ε)]
    convert! h₂ using 1
    field_simp
    ring
  refine ⟨fun t x ↦ t - x, fun ε t x ↦ (1 + ε) * t - x, fun ε t ↦ (ψ ε t : EReal),
    fun x s t hst ↦ by simpa using hst,
    ⟨fun ε hε ↦ ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ ?_⟩,
      ?_, fun ε hε ↦ ⟨by simp [hψ], ?_, fun t _ x hx ↦ ?_, fun s _ h ↦ by simp at h⟩,
      fun ε hε t ht ↦ ⟨?_, ?_⟩⟩, fun ε hε ↦ ?_⟩
  · have : 0 < 1 + ε := by linarith
    simpa using mul_le_mul_of_nonneg_left hst this.le
  · refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun p ↦
      tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_
    have h₁ : Tendsto (fun y : ℝ × ℝ × ℝ ↦ |y.1 * y.2.1|) (𝓝 0 ×ˢ 𝓝 p) (𝓝 0) := by
      rw [← nhds_prod_eq]
      simpa using (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ ↦ |y.1 * y.2.1|).tendsto (0, p)
    refine (h₁.mono_left (prod_mono_left _ nhdsWithin_le_nhds)).congr fun y ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    simp only [uncurry]
    ring_nf
  · exact (continuous_coe_real_ereal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hd hε t).continuousAt)).continuousOn
  · rw [← EReal.coe_eq_coe_iff.mp hx]
    simpa using (hd hε t).hasDerivWithinAt
  · have h₁ := Real.add_one_le_exp (-t / ε)
    have h₂ : ε * (-t / ε + 1) ≤ ε * Real.exp (-t / ε) := mul_le_mul_of_nonneg_left h₁ hε.le
    have h₃ : ε * (-t / ε + 1) = -t + ε := by field_simp
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [hψ]
    exact mul_nonneg (by linarith) (by linarith)
  · refine coe_le_barrier_iff.mpr fun y hy ↦ ?_
    have h₁ : Real.exp (-t / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    have h₂ : ε * Real.exp (-t / ε) ≤ ε := mul_le_of_le_one_right hε.le h₁
    have h₃ : (1 + ε) * (t - ε + ε * Real.exp (-t / ε)) ≤ (1 + ε) * t :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hψ]
    linarith [hy.2]
  · -- the completed graph of the barrier is the half-line `x = t`
    have hb {s : ℝ} (hs : 0 ≤ s) : barrier (fun t x ↦ t - x) 0 s = s :=
      le_antisymm (barrier_le hs (by simp)) (coe_le_barrier_iff.mpr fun y hy ↦ by linarith [hy.2])
    have hline {a b : ℝ} (h : (a, b) ∈ completedGraph (barrier (fun t x ↦ t - x) 0) 0 0) :
        a = b := by
      obtain ⟨ha, hb₀, h₁, h₂⟩ := h
      simp only at ha hb₀ h₁ h₂
      refine le_antisymm (le_of_forall_lt fun s hs ↦ ?_) (le_of_forall_gt fun s hs ↦ ?_)
      · obtain ⟨r, hsr, hra⟩ := exists_between (max_lt_iff.mpr ⟨hs, sub_one_lt a⟩)
        rcases lt_or_ge r 0 with hr | hr
        · linarith [(le_max_left _ _).trans_lt hsr]
        · have := EReal.coe_le_coe_iff.mp (hb hr ▸ h₁ r ⟨hr, hra⟩)
          linarith [(le_max_left _ _).trans_lt hsr]
      · obtain ⟨r, har, hrs⟩ := exists_between hs
        have := EReal.coe_le_coe_iff.mp (hb (ha.trans har.le) ▸ h₂ r har)
        linarith
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * r / ε + 1 + ε := ⟨_, rfl⟩
    have ht₀ : 0 ≤ t := by rw [ht]; positivity
    have hgap : 2 * (r : ℝ) ≤ ψ ε t - t := by
      have h₁ : ε * t = 2 * r + ε * (1 + ε) := by rw [ht]; field_simp; ring
      have h₂ : 0 ≤ (1 + ε) * (ε * Real.exp (-t / ε)) := by positivity
      rw [hψ]
      linarith
    refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem
      (show (t, ψ ε t) ∈ graph (fun t ↦ (ψ ε t : EReal)) 0 from ⟨ht₀, rfl⟩))
    refine Metric.le_infEDist.mpr fun ⟨a, b⟩ hab ↦ ?_
    obtain rfl := hline hab
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h₁ := (le_abs_self (ψ ε t - a)).trans (le_max_right |t - a| |ψ ε t - a|)
    have h₂ := (neg_le_abs (t - a)).trans (le_max_left |t - a| |ψ ε t - a|)
    linarith

end TimeMonotoneODEs
