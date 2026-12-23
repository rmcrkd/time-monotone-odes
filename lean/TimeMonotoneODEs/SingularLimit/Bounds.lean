/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# The two bounds of the singular limit

In the setting of the singular limit (`SingularFamily`), for small `ε`:

* `SingularFamily.eventually_lt`: the solution is above every level below the barrier;
* `SingularFamily.eventually_le`: it is at or below every level at which the field is negative.

The solutions are non-decreasing (`SingularFamily.monotoneOn`).
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

section maximal

variable {φ : ℝ → EReal}

/-- A maximal solution which is finite at `t` is finite on `[τ, T)` for some `T > t`, and solves the
equation there. -/
theorem IsMaximalSolution.exists_isSolution (hφ : IsMaximalSolution f τ ξ φ)
    (hξ : ∀ t ≥ τ, (ξ : EReal) ≤ φ t) {t : ℝ} (ht : τ ≤ t) (hfin : φ t ≠ ⊤) :
    ∃ T > t, IsSolution f τ ξ T (fun s ↦ (φ s).toReal) ∧
      ∀ s ∈ Ico τ T, ((φ s).toReal : EReal) = φ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hφ.continuousOn t ht).eventually (gt_mem_nhds hfin.lt_top))
  have hcoe : ∀ s ∈ Ico τ (t + r), ((φ s).toReal : EReal) = φ s := by
    refine fun s hs ↦ EReal.coe_toReal ?_ ((EReal.bot_lt_coe ξ).trans_le (hξ s hs.1)).ne'
    rcases le_total s t with hst | hst
    · exact fun h ↦ hfin ((hφ.blowUp s hs.1 (Or.inl h) t hst).trans h)
    · refine ne_of_lt (hsub ⟨?_, hs.1⟩)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2]
  refine ⟨t + r, by linarith, ⟨by simp [hφ.init], fun s hs ↦ ?_⟩, hcoe⟩
  exact (hφ.deriv s hs.1 _ (hcoe s hs).symm).mono Ico_subset_Ici_self

/-- A maximal solution between `ξ` and the barrier is non-decreasing. -/
theorem IsMaximalSolution.monotoneOn (hf : TimeMonotone f) (hφ : IsMaximalSolution f τ ξ φ)
    (hW : ∀ t ≥ τ, φ t ∈ Icc (ξ : EReal) (barrier f ξ t)) : MonotoneOn φ (Ici τ) := by
  intro s hs t ht hst
  rcases eq_or_ne (φ t) ⊤ with h | h
  · exact h ▸ le_top
  obtain ⟨T, hT, hsol, hcoe⟩ := hφ.exists_isSolution (fun t ht ↦ (hW t ht).1) ht h
  have hb : WithinBounds f τ ξ T fun s ↦ (φ s).toReal := fun u hu ↦ by
    have h := hW u hu.1
    rw [← hcoe u hu] at h
    exact ⟨EReal.coe_le_coe_iff.mp h.1, h.2⟩
  have h₀ := hsol.nonneg_start (lt_of_le_of_lt ht hT) fun u hu ↦ (hb u hu).1
  have hsT : s ∈ Ico τ T := ⟨hs, hst.trans_lt hT⟩
  rw [← hcoe s hsT, ← hcoe t ⟨ht, hT⟩]
  exact EReal.coe_le_coe_iff.mpr (monotoneOn_of_withinBounds hf h₀ hsol hb hsT ⟨ht, hT⟩ hst)

end maximal

/-- The scaled field `f / ε` is time-monotone. -/
theorem TimeMonotone.div_const (hf : TimeMonotone f) {ε : ℝ} (hε : 0 < ε) :
    TimeMonotone fun t x ↦ f t x / ε :=
  ⟨hf.continuous.div_const ε, fun _ _ hst x ↦ div_le_div_of_nonneg_right (hf.mono x hst) hε.le⟩

/-- The shifted field `f + c` is time-monotone. -/
theorem TimeMonotone.add_const (hf : TimeMonotone f) (c : ℝ) :
    TimeMonotone fun t x ↦ f t x + c :=
  ⟨hf.continuous.add_const c, fun _ _ hst x ↦ by simpa using hf.mono x hst⟩

/-- Scaling the field does not move the barrier. -/
theorem barrier_div_const {ε : ℝ} (hε : 0 < ε) :
    barrier (fun t x ↦ f t x / ε) ξ = barrier f ξ := by
  ext t
  simp [barrier, zeroLevels, div_le_iff₀ hε]

/-- Where `f t ·` is positive on `[ξ, x]`, it is bounded away from zero there at some earlier
time. -/
theorem exists_pos_lower_bound (hf : TimeMonotone f) {t x : ℝ} (hτt : τ < t) (hξx : ξ ≤ x)
    (hpos : ∀ y ∈ Icc ξ x, 0 < f t y) : ∃ s ∈ Ico τ t, ∃ c > 0, ∀ y ∈ Icc ξ x, c ≤ f s y := by
  have hsub : ({t} : Set ℝ) ×ˢ Icc ξ x ⊆ {p : ℝ × ℝ | 0 < uncurry f p} := by
    rintro ⟨u, y⟩ ⟨rfl, hy⟩
    exact hpos y hy
  obtain ⟨U, V, hU, -, htU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt continuous_const hf.continuous) hsub
  have hU' : ∀ᶠ s in 𝓝[<] t, s ∈ U := nhdsWithin_le_nhds (hU.mem_nhds (htU rfl))
  obtain ⟨s, hsU, hs⟩ := (hU'.and (Ioo_mem_nhdsLT hτt)).exists
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ξ, le_rfl, hξx⟩
    (hf.continuous_level s).continuousOn
  exact ⟨s, ⟨hs.1.le, hs.2⟩, f s p, hUV (mk_mem_prod hsU (hKV hp)), isMinOn_iff.mp hmin⟩

namespace SingularFamily

variable {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal} {t x : ℝ}

/-- The limit of time-monotone fields is time-monotone. -/
theorem timeMonotone_limit (h : SingularFamily f τ ξ g φ) : TimeMonotone f := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨h.tendsto.continuous (hpos.mono fun ε hε ↦ (h.timeMonotone ε hε).continuous).frequently,
    fun s t hst x ↦ ?_⟩
  have hlim (p : ℝ × ℝ) := (tendstoLocallyUniformlyOn_univ.mpr h.tendsto).tendsto_at (mem_univ p)
  exact le_of_tendsto_of_tendsto (hlim (s, x)) (hlim (t, x))
    (hpos.mono fun ε hε ↦ (h.timeMonotone ε hε).mono x hst)

/-- The fields converge uniformly on compact sets of levels, at each time. -/
theorem tendstoUniformlyOn (h : SingularFamily f τ ξ g φ) (t a b : ℝ) :
    ∀ c > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ y ∈ Icc a b, |f t y - g ε t y| < c := fun c hc ↦ by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp
    h.tendsto _ (isCompact_singleton.prod isCompact_Icc)) c hc] with ε hε y hy
  exact hε (t, y) ⟨rfl, hy⟩

theorem monotoneOn (h : SingularFamily f τ ξ g φ) {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (φ ε) (Ici τ) :=
  (h.solution ε hε).monotoneOn ((h.timeMonotone ε hε).div_const hε)
    (by simpa only [barrier_div_const hε] using h.bounds ε hε)

/-- The speed of a solution: if `g ε ≥ c > 0` on `[ξ, x]` from the time `s` on, and the solution is
still at or below `x` at the time `t`, then it rose at speed at least `c / ε` in between, so
`c (t - s) ≤ ε (x - ξ)`. -/
theorem mul_sub_le (h : SingularFamily f τ ξ g φ) {ε s c : ℝ} (hε : 0 < ε) (hs : τ ≤ s)
    (hst : s < t) (hlow : ∀ y ∈ Icc ξ x, c ≤ g ε s y) (hx : φ ε t ≤ x) :
    c * (t - s) ≤ ε * (x - ξ) := by
  obtain ⟨T, hT, hsol, hcoe⟩ := (h.solution ε hε).exists_isSolution
    (fun t ht ↦ (h.bounds ε hε t ht).1) (hs.trans hst.le) (hx.trans_lt (EReal.coe_lt_top x)).ne
  have hsubI : Icc s t ⊆ Ico τ T := fun u hu ↦ ⟨hs.trans hu.1, hu.2.trans_lt hT⟩
  have hmem : ∀ u ∈ Icc s t, (φ ε u).toReal ∈ Icc ξ x := fun u hu ↦ by
    have h1 := (h.bounds ε hε u (hs.trans hu.1)).1
    have h2 := (h.monotoneOn hε (hs.trans hu.1) (hs.trans hst.le) hu.2).trans hx
    rw [← hcoe u (hsubI hu)] at h1 h2
    exact ⟨EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩
  have hd : ∀ u ∈ interior (Icc s t), HasDerivAt (fun u ↦ (φ ε u).toReal)
      (g ε u (φ ε u).toReal / ε) u := fun u hu ↦ by
    rw [interior_Icc] at hu
    exact (hsol.deriv u (hsubI (Ioo_subset_Icc_self hu))).hasDerivAt
      (Ico_mem_nhds (hs.trans_lt hu.1) (hu.2.trans hT))
  have hrise := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (C := c / ε)
    (fun u hu ↦ ((hsol.deriv u (hsubI hu)).continuousWithinAt).mono hsubI)
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have huI := interior_subset hu
      rw [(hd u hu).deriv]
      gcongr
      exact (hlow _ (hmem u huI)).trans ((h.timeMonotone ε hε).mono _ huI.1))
    s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst.le
  have h3 : c * (t - s) / ε ≤ x - ξ := by
    rw [mul_div_right_comm]
    linarith [(hmem s ⟨le_rfl, hst.le⟩).1, (hmem t ⟨hst.le, le_rfl⟩).2]
  rwa [div_le_iff₀ hε, mul_comm (x - ξ)] at h3

/-- Lower bound: for small `ε` the solution is above every level `x` below the barrier, as `g ε` is
bounded away from zero on `[ξ, x]` from some time before `t` on. -/
theorem eventually_lt (h : SingularFamily f τ ξ g φ) (ht : τ < t)
    (hx : (x : EReal) < barrier f ξ t) : ∀ᶠ ε in 𝓝[>] 0, (x : EReal) < φ ε t := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  rcases lt_or_ge x ξ with hxξ | hξx
  · exact hε.mono fun ε hε ↦ (EReal.coe_lt_coe_iff.mpr hxξ).trans_le (h.bounds ε hε t ht.le).1
  obtain ⟨s, hs, c, hc, hlow⟩ := exists_pos_lower_bound h.timeMonotone_limit ht hξx
    fun y hy ↦ pos_of_lt_barrier hy.1 ((EReal.coe_le_coe_iff.mpr hy.2).trans_lt hx)
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (x - ξ)) (𝓝[>] 0) (𝓝 (0 * (x - ξ))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  rw [zero_mul] at hlim
  filter_upwards [hε, hlim.eventually (gt_mem_nhds (mul_pos (half_pos hc) (sub_pos.2 hs.2))),
    h.tendstoUniformlyOn s ξ x (c / 2) (half_pos hc)] with ε hε hεs hεn
  refine not_le.mp fun hcon ↦ hεs.not_ge (h.mul_sub_le hε hs.1 hs.2 (fun y hy ↦ ?_) hcon)
  linarith [hlow y hy, (abs_lt.mp (hεn y hy)).2]

/-- Upper bound: for small `ε` the solution is at or below every level at which the field is
negative, as `g ε` is negative there too. In particular, it has not blown up. -/
theorem eventually_le (h : SingularFamily f τ ξ g φ) (ht : τ ≤ t) (hξx : ξ ≤ x)
    (hx : f t x < 0) : ∀ᶠ ε in 𝓝[>] 0, φ ε t ≤ x := by
  filter_upwards [self_mem_nhdsWithin, h.tendstoUniformlyOn t x x (-f t x) (by linarith)]
    with ε hε hεn
  have h2 := abs_lt.mp (hεn x ⟨le_rfl, le_rfl⟩)
  exact (h.bounds ε hε t ht).2.trans (barrier_le hξx (by linarith [h2.1]))

end SingularFamily

end TimeMonotoneODEs
