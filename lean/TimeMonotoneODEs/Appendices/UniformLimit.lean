/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Polya
public import TimeMonotoneODEs.SingularLimit

/-!
# From graphs to uniform convergence

Non-decreasing paths whose graphs converge to the completed graph of `ψ` converge uniformly on
compact sets if `ψ` is continuous, and their inverses do if `ψ` is strictly increasing.

## Main statements

* `tendstoUniformlyOn_of_attouchWets`, `tendstoUniformlyOn_firstTime`: the two statements above, for
  any non-decreasing paths.
* `singularLimit_uniform`, `singularLimit_firstTime`: the same for the singular limit.
* `coe_firstTime_barrier`: the inverse of the barrier is the running maximum of the zero path.

## References

* `maths/appendices/a-zero-path.md`
* `maths/3-singular-limit.md`, the corollary to Theorem 2
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

/-- The first time from `τ` on at which the path `ψ` is at or above `x`: the inverse of `ψ`, if `ψ`
is continuous and strictly increasing. -/
noncomputable def firstTime (ψ : ℝ → EReal) (τ x : ℝ) : ℝ :=
  sInf {t : ℝ | τ ≤ t ∧ (x : EReal) ≤ ψ t}

section firstTime

variable {ψ : ℝ → EReal} {τ x t : ℝ}

theorem firstTime_le (ht : τ ≤ t) (hx : x ≤ ψ t) : firstTime ψ τ x ≤ t :=
  csInf_le ⟨τ, fun _ h ↦ h.1⟩ ⟨ht, hx⟩

theorem le_firstTime (hne : ∃ t ≥ τ, (x : EReal) ≤ ψ t) {s : ℝ}
    (h : ∀ t ≥ τ, (x : EReal) ≤ ψ t → s ≤ t) : s ≤ firstTime ψ τ x :=
  le_csInf (hne.imp fun _ h ↦ h) fun t ht ↦ h t ht.1 ht.2

theorem le_firstTime_self (hne : ∃ t ≥ τ, (x : EReal) ≤ ψ t) : τ ≤ firstTime ψ τ x :=
  le_firstTime hne fun _ h _ ↦ h

/-- Before its first time at `x`, a path is below `x`. -/
theorem lt_of_lt_firstTime (hτ : τ ≤ t) (ht : t < firstTime ψ τ x) : ψ t < x :=
  not_le.mp fun h ↦ (firstTime_le hτ h).not_gt ht

/-- After its first time at `x`, a non-decreasing path is at or above `x`. -/
theorem le_of_firstTime_lt (hψ : MonotoneOn ψ (Ici τ)) (hne : ∃ t ≥ τ, (x : EReal) ≤ ψ t)
    (ht : firstTime ψ τ x < t) : x ≤ ψ t := by
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (hne.imp fun _ h ↦ h) ht
  exact hs.2.trans (hψ hs.1 (hs.1.trans hst.le) hst.le)

theorem monotoneOn_firstTime {s : Set ℝ} (hne : ∀ x ∈ s, ∃ t ≥ τ, (x : EReal) ≤ ψ t) :
    MonotoneOn (firstTime ψ τ) s := fun _ _ y hy hxy ↦
  le_firstTime (hne y hy) fun _ ht h ↦ firstTime_le ht ((EReal.coe_le_coe_iff.mpr hxy).trans h)

/-- **The first time of the barrier** at the level `x` is the running maximum of the zero path over
`[ξ, x)`, or `τ` if that is later. -/
theorem coe_firstTime_barrier {f : ℝ → ℝ → ℝ} {ξ : ℝ} (hf : TimeMonotone f)
    (hne : ∃ t ≥ τ, (x : EReal) ≤ barrier f ξ t) :
    (firstTime (barrier f ξ) τ x : EReal) = max (τ : EReal) (⨆ y ∈ Ico ξ x, zeroPath f y) := by
  -- the barrier is at or above `x` exactly when every level of `[ξ, x)` is open
  have hiff (t : ℝ) : (x : EReal) ≤ barrier f ξ t ↔ ∀ y ∈ Ico ξ x, zeroPath f y < t := by
    simp only [coe_le_barrier_iff, zeroPath_lt_iff hf, mem_Ico]
    exact ⟨fun h y hy ↦ not_le.mp fun hle ↦ hy.2.not_ge (h y ⟨hy.1, hle⟩),
      fun h y hy ↦ not_lt.mp fun hlt ↦ (h y ⟨hy.1, hlt⟩).not_ge hy.2⟩
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (max_le
    (EReal.coe_le_coe_iff.mpr (le_firstTime_self hne)) (iSup₂_le fun y hy ↦
      le_of_forall_gt fun c hc ↦ ?_))
  · obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (firstTime_le (EReal.coe_le_coe_iff.mp
      ((le_max_left _ _).trans ht.le)) ((hiff t).mpr fun y hy ↦ ?_))) htc
    exact ((le_iSup₂ (f := fun y (_ : y ∈ Ico ξ x) ↦ zeroPath f y) y hy).trans
      (le_max_right _ _)).trans_lt ht
  · obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (hne.imp fun _ h ↦ h)
      (EReal.coe_lt_coe_iff.mp ht)
    exact ((hiff s).mp hs.2 y hy).trans ((EReal.coe_lt_coe_iff.mpr hst).trans htc)

end firstTime

variable {ι : Type*} {l : Filter ι} {φ : ι → ℝ → EReal} {ψ : ℝ → EReal} {τ ξ : ℝ}

section graphs

variable (hinit : ∀ᶠ i in l, φ i τ = ξ) (hmono : ∀ᶠ i in l, MonotoneOn (φ i) (Ici τ))
  (hψ : Monotone ψ) (hξψ : ∀ t, (ξ : EReal) ≤ ψ t)
  (h : TendstoAttouchWets (fun i ↦ graph (φ i) τ) l (completedGraph ψ τ ξ))
include hinit h

/-- Close to every point of the completed graph there are points of the graphs. -/
theorem eventually_exists_dist_lt {p : ℝ × ℝ} (hp : p ∈ completedGraph ψ τ ξ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∃ q ∈ graph (φ i) τ, dist p q < δ := by
  have hlim := (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ p)
  simp only [infDist_zero_of_mem hp] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), hinit] with i hi hiτ
  exact (infDist_lt_iff (s := graph (φ i) τ) ⟨(τ, ξ), le_rfl, hiτ⟩).mp hi

include hmono hψ hξψ

/-- If `ψ t < y`, then at any earlier time the paths are in the end below `y`. -/
theorem eventually_lt_of_graph {s t y : ℝ} (hs : τ ≤ s) (hst : s < t) (hy : ψ t < y) :
    ∀ᶠ i in l, φ i s < y := by
  obtain ⟨m, hsm, hmt⟩ := exists_between hst
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ψ m = x := ⟨_, (EReal.coe_toReal
    ((hψ hmt.le).trans_lt (hy.trans (EReal.coe_lt_top y))).ne
    ((EReal.bot_lt_coe ξ).trans_le (hξψ m)).ne').symm⟩
  have hxy : x < y := EReal.coe_lt_coe_iff.mp (hx ▸ (hψ hmt.le).trans_lt hy)
  have hp : (m, x) ∈ completedGraph ψ τ ξ := ⟨hs.trans hsm.le, EReal.coe_le_coe_iff.mp (hx ▸ hξψ m),
    fun u hu ↦ hx ▸ hψ hu.2.le, fun u hu ↦ hx ▸ hψ (le_of_lt hu)⟩
  filter_upwards [hmono, eventually_exists_dist_lt hinit h hp
    (lt_min (sub_pos.mpr hsm) (sub_pos.mpr hxy))] with i him ⟨q, hq, hpq⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hpq
  have h1 := min_le_left (m - s) (y - x)
  have h2 := min_le_right (m - s) (y - x)
  refine (him hs hq.1 (by linarith [hpq.1.2])).trans_lt ?_
  rw [hq.2]
  exact EReal.coe_lt_coe_iff.mpr (by linarith [hpq.2.1])

omit hξψ in
/-- If `y < ψ s`, then at any later time the paths are in the end above `y`. -/
theorem eventually_gt_of_graph {s t y : ℝ} (hs : τ ≤ s) (hst : s < t) (hy : (y : EReal) < ψ s) :
    ∀ᶠ i in l, (y : EReal) < φ i t := by
  rcases lt_or_ge y ξ with hyξ | hξy
  · filter_upwards [hinit, hmono] with i hi him
    exact (hi ▸ EReal.coe_lt_coe_iff.mpr hyξ).trans_le (him self_mem_Ici (hs.trans hst.le)
      (hs.trans hst.le))
  -- a level `x` just above `y`, and the first time `u` at which `ψ` is above it
  obtain ⟨x, hyx, hx⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hyx := EReal.coe_lt_coe_iff.mp hyx
  have hne : ∃ t ≥ τ, (x : EReal) ≤ ψ t := ⟨s, hs, hx.le⟩
  have hp : (firstTime ψ τ x, x) ∈ completedGraph ψ τ ξ :=
    ⟨le_firstTime_self hne, hξy.trans hyx.le, fun u hu ↦ (lt_of_lt_firstTime hu.1 hu.2).le,
      fun u hu ↦ le_of_firstTime_lt (hψ.monotoneOn _) hne hu⟩
  have hus : firstTime ψ τ x ≤ s := firstTime_le hs hx.le
  filter_upwards [hmono, eventually_exists_dist_lt hinit h hp
    (lt_min (sub_pos.mpr hst) (sub_pos.mpr hyx))] with i him ⟨q, hq, hpq⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hpq
  have h1 := min_le_left (t - s) (x - y)
  have h2 := min_le_right (t - s) (x - y)
  refine lt_of_lt_of_le ?_ (him hq.1 (hs.trans hst.le) (by linarith [hpq.1.1]))
  rw [hq.2]
  exact EReal.coe_lt_coe_iff.mpr (by linarith [hpq.2.2])

/-- Where the limit is continuous, and finite, the paths converge. -/
theorem tendsto_of_attouchWets {t : ℝ} (ht : τ < t) (hc : ContinuousAt ψ t) :
    Tendsto (fun i ↦ φ i t) l (𝓝 (ψ t)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨y, hay, hy⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    obtain ⟨s, hs, hsI⟩ := (((hc.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT ht)).exists
    exact (eventually_gt_of_graph hinit hmono hψ h hsI.1.le hsI.2 hs).mono fun i ↦ hay.trans
  · obtain ⟨y, hy, hya⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    obtain ⟨s, hs, hts⟩ := (((hc.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi t))).exists
    exact (eventually_lt_of_graph hinit hmono hψ hξψ h ht.le hts hs).mono fun i hi ↦ hi.trans hya

/-- **If the limit is continuous, the paths converge uniformly on compact sets.** On an interval
`[a, b]` on which `ψ` is continuous and finite, the paths are in the end finite, and converge
uniformly to `ψ`. The interval may start at `τ` if `ψ τ = ξ`. -/
theorem tendstoUniformlyOn_of_attouchWets {a b : ℝ} (ha : τ ≤ a) (hτ : a = τ → ψ τ = ξ)
    (hc : ∀ t ∈ Icc a b, ContinuousAt ψ t) (hfin : ψ b ≠ ⊤) :
    (∀ᶠ i in l, ∀ t ∈ Icc a b, φ i t ≠ ⊤) ∧
      TendstoUniformlyOn (fun i t ↦ (φ i t).toReal) (fun t ↦ (ψ t).toReal) l (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge, tendstoUniformlyOn_empty]
  have hbot (t : ℝ) : ψ t ≠ ⊥ := ((EReal.bot_lt_coe ξ).trans_le (hξψ t)).ne'
  have htop {t : ℝ} (ht : t ≤ b) : ψ t ≠ ⊤ := ((hψ ht).trans_lt hfin.lt_top).ne
  have hpt : ∀ t ∈ Icc a b, Tendsto (fun i ↦ φ i t) l (𝓝 (ψ t)) := fun t ht ↦ by
    rcases (ha.trans ht.1).eq_or_lt with rfl | hlt
    · rw [hτ (le_antisymm ht.1 ha)]
      exact tendsto_const_nhds.congr' (hinit.mono fun i hi ↦ hi.symm)
    · exact tendsto_of_attouchWets hinit hmono hψ hξψ h hlt (hc t ht)
  have hfin' : ∀ᶠ i in l, ∀ t ∈ Icc a b, φ i t ≠ ⊤ := by
    filter_upwards [(hpt b ⟨hab, le_rfl⟩).eventually (gt_mem_nhds hfin.lt_top), hmono]
      with i hi him t ht
    exact ((him (ha.trans ht.1) (ha.trans hab) ht.2).trans_lt hi).ne
  refine ⟨hfin', tendstoUniformlyOn_Icc_of_monotoneOn hab ?_ (fun t ht ↦ ?_) fun t ht ↦ ?_⟩
  · filter_upwards [hfin', hmono, hinit] with i hi him hiτ s hs t ht hst
    refine EReal.toReal_le_toReal (him (ha.trans hs.1) (ha.trans ht.1) hst) ?_ (hi t ht)
    have := him self_mem_Ici (ha.trans hs.1) (ha.trans hs.1)
    exact ((hiτ ▸ EReal.bot_lt_coe ξ).trans_le this).ne'
  · exact ((EReal.tendsto_toReal (htop ht.2) (hbot t)).comp (hc t ht)).mono_left
      nhdsWithin_le_nhds
  · exact (EReal.tendsto_toReal (htop ht.2) (hbot t)).comp (hpt t ht)

/-- **If the limit is strictly increasing, the inverses converge uniformly on compact sets.** Let
`ψ` be strictly increasing as long as it is finite. Then the first times at the levels `x ∈ [ξ, X]`
converge uniformly, for every level `X` that `ψ` passes. -/
theorem tendstoUniformlyOn_firstTime (hs : StrictMonoOn ψ {t | τ ≤ t ∧ ψ t ≠ ⊤}) {X : ℝ}
    (hX : ∃ t ≥ τ, (X : EReal) < ψ t) :
    TendstoUniformlyOn (fun i ↦ firstTime (φ i) τ) (firstTime ψ τ) l (Icc ξ X) := by
  rcases lt_or_ge X ξ with hXξ | hξX
  · simp [Icc_eq_empty hXξ.not_ge, tendstoUniformlyOn_empty]
  obtain ⟨T, hT, hXT⟩ := hX
  have hne : ∀ x ∈ Icc ξ X, ∃ t ≥ τ, (x : EReal) ≤ ψ t := fun x hx ↦
    ⟨T, hT, (EReal.coe_le_coe_iff.mpr hx.2).trans hXT.le⟩
  have hne' : ∀ᶠ i in l, ∀ x ∈ Icc ξ X, ∃ t ≥ τ, (x : EReal) ≤ φ i t := by
    filter_upwards [eventually_gt_of_graph hinit hmono hψ h hT (lt_add_one T) hXT]
      with i hi x hx
    exact ⟨T + 1, by linarith, (EReal.coe_le_coe_iff.mpr hx.2).trans hi.le⟩
  -- after its first time at `x`, `ψ` is above `x`
  have hafter : ∀ x ∈ Icc ξ X, ∀ t > firstTime ψ τ x, (x : EReal) < ψ t := by
    intro x hx t ht
    obtain ⟨s, hs₁, hst⟩ := exists_between ht
    have hτs : τ ≤ s := (le_firstTime_self (hne x hx)).trans hs₁.le
    have hxs := le_of_firstTime_lt (hψ.monotoneOn _) (hne x hx) hs₁
    by_cases htop : ψ t = ⊤
    · exact htop ▸ EReal.coe_lt_top x
    · exact hxs.trans_lt (hs ⟨hτs, ((hψ hst.le).trans_lt (Ne.lt_top htop)).ne⟩
        ⟨hτs.trans hst.le, htop⟩ hst)
  refine tendstoUniformlyOn_Icc_of_monotoneOn hξX
    (hne'.mono fun i hi ↦ monotoneOn_firstTime hi) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · -- the first time of `ψ` is continuous in the level
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases lt_or_ge a τ with haτ | haτ
      · exact eventually_mem_nhdsWithin.mono fun y hy ↦ haτ.trans_le (le_firstTime_self (hne y hy))
      obtain ⟨b, hab, hb⟩ := exists_between ha
      have hlt := lt_of_lt_firstTime (haτ.trans hab.le) hb
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_coe_real_ereal.continuousAt.eventually (lt_mem_nhds hlt))] with y hy hyb
      refine hab.trans_le (le_firstTime (hne y hy) fun t ht hyt ↦ ?_)
      by_contra hcon
      exact (hyb.trans_le hyt).not_ge (hψ (not_le.mp hcon).le)
    · obtain ⟨b, hb, hba⟩ := exists_between ha
      have hτb : τ ≤ b := (le_firstTime_self (hne x hx)).trans hb.le
      filter_upwards [nhdsWithin_le_nhds
        (continuous_coe_real_ereal.continuousAt.eventually (gt_mem_nhds (hafter x hx b hb)))]
        with y hy using (firstTime_le hτb hy.le).trans_lt hba
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases lt_or_ge a τ with haτ | haτ
      · exact hne'.mono fun i hi ↦ haτ.trans_le (le_firstTime_self (hi x hx))
      obtain ⟨b, hab, hb⟩ := exists_between ha
      obtain ⟨c, hbc, hc⟩ := exists_between hb
      filter_upwards [hne', hmono, eventually_lt_of_graph hinit hmono hψ hξψ h (haτ.trans hab.le)
        hbc (lt_of_lt_firstTime ((haτ.trans hab.le).trans hbc.le) hc)] with i hi him hib
      refine hab.trans_le (le_firstTime (hi x hx) fun t ht hxt ↦ ?_)
      by_contra hcon
      exact (hib.trans_le hxt).not_ge (him ht (haτ.trans hab.le) (not_le.mp hcon).le)
    · obtain ⟨b, hb, hba⟩ := exists_between ha
      obtain ⟨c, hbc, hca⟩ := exists_between hba
      have hτb : τ ≤ b := (le_firstTime_self (hne x hx)).trans hb.le
      filter_upwards [eventually_gt_of_graph hinit hmono hψ h hτb hbc (hafter x hx b hb)]
        with i hi using (firstTime_le (hτb.trans hbc.le) hi.le).trans_lt hca

end graphs

section singularLimit

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal}

/-- **Corollary to Result 2.** If the graphs converge, as in `singularLimit_graph`, the solutions
converge uniformly on every interval `[a, b]` on which the barrier is continuous and finite. The
interval may start at `τ` if the barrier does start at `ξ`. -/
theorem singularLimit_uniform (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    {a b : ℝ} (ha : τ ≤ a) (hτ : a = τ → barrier f ξ τ = ξ)
    (hc : ∀ t ∈ Icc a b, ContinuousAt (barrier f ξ) t) (hfin : barrier f ξ b ≠ ⊤) :
    (∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc a b, φ ε t ≠ ⊤) ∧ TendstoUniformlyOn
      (fun ε t ↦ (φ ε t).toReal) (fun t ↦ (barrier f ξ t).toReal) (𝓝[>] 0) (Icc a b) :=
  tendstoUniformlyOn_of_attouchWets
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ (h.solution _ hε).init)
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ h.monotoneOn hε)
    (monotone_barrier h.timeMonotone_limit) le_barrier hG ha hτ hc hfin

/-- **Corollary to Result 2, for the inverses.** If the graphs converge, and the barrier is strictly
increasing as long as it is finite, then the first times of the solutions at each level converge to
that of the barrier, uniformly on `[ξ, X]` for every level `X` that the barrier passes. -/
theorem singularLimit_firstTime (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    (hs : StrictMonoOn (barrier f ξ) {t | τ ≤ t ∧ barrier f ξ t ≠ ⊤}) {X : ℝ}
    (hX : ∃ t ≥ τ, (X : EReal) < barrier f ξ t) :
    TendstoUniformlyOn (fun ε ↦ firstTime (φ ε) τ) (firstTime (barrier f ξ) τ) (𝓝[>] 0)
      (Icc ξ X) :=
  tendstoUniformlyOn_firstTime
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ (h.solution _ hε).init)
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ h.monotoneOn hε)
    (monotone_barrier h.timeMonotone_limit) le_barrier hG hs hX

end singularLimit

end TimeMonotoneODEs
