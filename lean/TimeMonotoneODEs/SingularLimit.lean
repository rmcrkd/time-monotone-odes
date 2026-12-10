/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit.ArcTime

/-!
# The singular limit

For each `ε > 0` let `φ ε` solve `ε x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)` within the bounds,
where `f` is time-monotone and the barrier is finite. This file proves that `φ ε` tends to the
barrier as `ε → 0`, at every time and as graphs.

## Main definitions

* `completedGraph f τ ξ T₀`: the graph of the barrier over `[τ, T₀]`, with a vertical segment
  across each jump, and one at `τ` from `ξ`.
  `mem_completedGraph_iff` shows that it is this set.

## Main statements

* `singularLimit_pointwise`: `φ ε t → barrier f ξ t` at every `t ∈ (τ, T)`. Below the barrier the
  field is bounded away from zero on a rectangle reaching back in time, so a solution still below
  the barrier would have climbed out of the rectangle once `ε` is small.
* `singularLimit_hausdorff`: over every horizon `[τ, T₀]` with `T₀ ∈ (τ, T)`, the graph of `φ ε`
  converges in Hausdorff distance to the completed graph of the barrier. In the arc coordinate
  `r = t + x` the arc times of `φ ε` converge to those of the barrier, uniformly by Pólya's lemma,
  and the parametrisations by arc time put every point of one graph close to the other.

## Implementation notes

The Hausdorff distance is `hausdorffEDist`, with values in `[0, ∞]`. The plane `ℝ × ℝ` carries the
sup metric; the Euclidean metric is within a factor `√2` of it, so the limit is the same.

## References

* `maths/singular-limit.md`
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ} {T T₀ : ℝ} {φ : ℝ → ℝ → ℝ}

/-- The completed graph of the barrier over `[τ, T₀]`: its graph with a vertical segment across
each jump and one at `τ` from `ξ`, traced in the arc coordinate by
`r ↦ (barrierArcTime r, r - barrierArcTime r)` for `r ∈ [τ + ξ, T₀ + barrier T₀]`. -/
noncomputable def completedGraph (f : ℝ → ℝ → ℝ) (τ ξ T₀ : ℝ) : Set (ℝ × ℝ) :=
  (fun r ↦ (barrierArcTime f τ ξ T₀ r, r - barrierArcTime f τ ξ T₀ r)) ''
    Icc (τ + ξ) (T₀ + barrier f ξ T₀)

/-- The completed graph is the graph of the barrier with its jumps filled in: `(t, x)` lies on it
exactly when `t ∈ [τ, T₀]`, `ξ ≤ x ≤ barrier T₀`, and the barrier is at most `x` before `t` and at
least `x` after `t`. So above each time `t` it is the segment between the left and right limits of
the barrier, where the left limit at `τ` is `ξ` and the right limit at `T₀` is `barrier T₀`. -/
theorem mem_completedGraph_iff (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) (hτ : τ ≤ T₀)
    {t x : ℝ} : (t, x) ∈ completedGraph f τ ξ T₀ ↔ t ∈ Icc τ T₀ ∧ ξ ≤ x ∧
      x ≤ barrier f ξ T₀ ∧ (∀ s ∈ Ico τ t, barrier f ξ s ≤ x) ∧
      ∀ s ∈ Ioc t T₀, x ≤ barrier f ξ s := by
  have hmono := monotoneOn_barrier hf hB
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    set t' := barrierArcTime f τ ξ T₀ r
    have hI : t' ∈ Icc τ T₀ := barrierArcTime_mem_Icc hτ r
    -- before `t'` the barrier is at most `r - t'`: else it is above at a time just before `t'`
    have hbefore : ∀ s ∈ Ico τ t', barrier f ξ s ≤ r - t' := by
      intro s hs
      by_contra h
      have h := not_le.mp h
      have hm : max s (r - barrier f ξ s) < t' := max_lt hs.2 (by linarith)
      have hu₁ : max s (r - barrier f ξ s) < (max s (r - barrier f ξ s) + t') / 2 := by linarith
      have hu₂ : (max s (r - barrier f ξ s) + t') / 2 < t' := by linarith
      have hsu := (le_max_left s (r - barrier f ξ s)).trans hu₁.le
      have hru := (le_max_right s (r - barrier f ξ s)).trans_lt hu₁
      have h1 := lt_of_lt_barrierArcTime hf hB hτ (hs.1.trans hsu) hu₂
      have h2 := hmono hs.1 (hs.1.trans hsu) hsu
      linarith
    -- after `t'` the barrier is at least `r - t'`: else it is below at a time just after `t'`
    have hafter : ∀ s ∈ Ioc t' T₀, r - t' ≤ barrier f ξ s := by
      intro s hs
      by_contra h
      have h := not_le.mp h
      have hm : t' < min s (r - barrier f ξ s) := lt_min hs.1 (by linarith)
      have hu₁ : t' < (t' + min s (r - barrier f ξ s)) / 2 := by linarith
      have hu₂ : (t' + min s (r - barrier f ξ s)) / 2 < min s (r - barrier f ξ s) := by linarith
      have hus := hu₂.le.trans (min_le_left s (r - barrier f ξ s))
      have hur := hu₂.trans_le (min_le_right s (r - barrier f ξ s))
      have huI : (t' + min s (r - barrier f ξ s)) / 2 ∈ Icc τ T₀ :=
        ⟨hI.1.trans hu₁.le, hus.trans hs.2⟩
      have h1 := lt_of_barrierArcTime_lt hτ huI hu₁
      have h2 := hmono huI.1 (huI.1.trans hus) hus
      linarith
    refine ⟨hI, ?_, ?_, hbefore, hafter⟩
    · rcases eq_or_lt_of_le hI.1 with h | h
      · rw [← h]; linarith [hr.1]
      · linarith [hbefore τ ⟨le_rfl, h⟩, le_barrier hf hB (le_refl τ)]
    · rcases eq_or_lt_of_le hI.2 with h | h
      · rw [h]; linarith [hr.2]
      · exact hafter T₀ ⟨h, le_rfl⟩
  · rintro ⟨ht, hξx, hxT, hbefore, hafter⟩
    refine ⟨t + x, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have heq : barrierArcTime f τ ξ T₀ (t + x) = t := by
      apply le_antisymm
      · refine csSup_le (insert_nonempty τ _) ?_
        rintro u (rfl | ⟨huI, hu⟩)
        · exact ht.1
        · by_contra h
          linarith [hafter u ⟨not_le.mp h, huI.2⟩]
      · by_contra h
        have h := not_le.mp h
        have hI : barrierArcTime f τ ξ T₀ (t + x) ∈ Icc τ T₀ := barrierArcTime_mem_Icc hτ _
        have hu : (barrierArcTime f τ ξ T₀ (t + x) + t) / 2 ∈ Ico τ t :=
          ⟨by linarith [hI.1], by linarith⟩
        have hle : (barrierArcTime f τ ξ T₀ (t + x) + t) / 2 ≤ barrierArcTime f τ ξ T₀ (t + x) :=
          le_csSup (barrierArcTime_bddAbove hτ _) (mem_insert_of_mem τ
            ⟨⟨hu.1, hu.2.le.trans ht.2⟩, by linarith [hbefore _ hu, hu.2]⟩)
        linarith
    simp only [heq, add_sub_cancel_left]

/-- The singular limit at every time: for each `ε > 0` let `φ ε` solve `ε x' = f (t, x)` from
`(τ, ξ)` on `[τ, T)` within the bounds. Then `φ ε t` tends to the barrier at `t` as `ε → 0`, at
every `t ∈ (τ, T)`. -/
theorem singularLimit_pointwise (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {T : ℝ}
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) {t : ℝ} (ht : t ∈ Ioo τ T) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have htI : t ∈ Ico τ T := ⟨ht.1.le, ht.2⟩
  by_cases hx : barrier f ξ t - η / 2 ≤ ξ
  · refine ⟨1, one_pos, ?_⟩
    intro ε hε _
    have h := hW ε hε t htI
    have h2 := (hW ε hε).le_barrier hf hB htI
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h2]⟩
  · have hx' : ξ < barrier f ξ t - η / 2 := not_le.mp hx
    obtain ⟨s, hs, c, hc, hlow⟩ := exists_pos_lower_bound hf ht.1 hx'.le
      (by linarith : barrier f ξ t - η / 2 < barrier f ξ t)
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = barrier f ξ t - η / 2 := ⟨_, rfl⟩
    rw [← hxdef] at hx' hlow
    have hδ : 0 < c * (t - s) / (x - ξ) :=
      div_pos (mul_pos hc (by linarith [hs.2])) (by linarith)
    refine ⟨c * (t - s) / (x - ξ), hδ, ?_⟩
    intro ε hε hdist
    have hε0 : 0 < ε := hε
    have hεlt : ε < c * (t - s) / (x - ξ) := by
      rw [Real.dist_eq, sub_zero] at hdist
      exact (abs_lt.mp hdist).2
    have hbε := hW ε hε0
    have hsol := hφ ε hε0
    have hge : x ≤ φ ε t := by
      by_contra hcon
      have hlt : φ ε t < x := not_le.mp hcon
      have hsubI : Icc s t ⊆ Ico τ T := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
      have cφ : ContinuousOn (φ ε) (Icc s t) := fun u hu ↦
        ((hsol.deriv u (hsubI hu)).continuousWithinAt).mono hsubI
      -- the solution is non-decreasing on `[s, t]`, so it stays in the rectangle
      have hmono : MonotoneOn (φ ε) (Icc s t) :=
        (monotoneOn_of_scaled hf hε0 hsol hbε).mono hsubI
      -- there its slope is at least `c / ε`
      have hmono2 : MonotoneOn (fun u ↦ φ ε u - c / ε * u) (Icc s t) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
          (cφ.sub (continuousOn_const.mul continuousOn_id))
          (f' := fun u ↦ f u (φ ε u) / ε - c / ε * 1) ?_ ?_
        · intro u hu
          rw [interior_Icc] at hu ⊢
          exact ((hsol.deriv u (hsubI (Ioo_subset_Icc_self hu))).mono
            (Ioo_subset_Icc_self.trans hsubI)).sub ((hasDerivWithinAt_id u _).const_mul (c / ε))
        · intro u hu
          rw [interior_Icc] at hu
          have huI : u ∈ Icc s t := Ioo_subset_Icc_self hu
          have h1 : φ ε u ≤ φ ε t := hmono huI ⟨hs.2.le, le_rfl⟩ huI.2
          have h2 : ξ ≤ φ ε u := (hbε u (hsubI huI)).1
          have h3 : c ≤ f u (φ ε u) := hlow u huI (φ ε u) ⟨h2, by linarith⟩
          have h4 : c / ε ≤ f u (φ ε u) / ε := by gcongr
          change 0 ≤ f u (φ ε u) / ε - c / ε * 1
          linarith
      have h5 : φ ε s - c / ε * s ≤ φ ε t - c / ε * t :=
        hmono2 ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2.le
      have h6 : ξ ≤ φ ε s := (hbε s (hsubI ⟨le_rfl, hs.2.le⟩)).1
      have h7 : c * (t - s) / ε < x - ξ := by
        have h : c * (t - s) / ε = c / ε * t - c / ε * s := by ring
        rw [h]; linarith
      rw [div_lt_iff₀ hε0] at h7
      have h8 : ε * (x - ξ) < c * (t - s) := (lt_div_iff₀ (by linarith : (0 : ℝ) < x - ξ)).mp hεlt
      nlinarith
    have h := hbε.le_barrier hf hB htI
    rw [hxdef] at hge
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [h]⟩


/-- The singular limit of the graphs: for each `ε > 0` let `φ ε` solve `ε x' = f (t, x)` from
`(τ, ξ)` on `[τ, T)` within the bounds. Over a horizon `[τ, T₀]` with `T₀ ∈ (τ, T)`, the graph of
`φ ε` converges in Hausdorff distance to the completed graph of the barrier as `ε → 0`. The plane
`ℝ × ℝ` carries the sup metric; the Euclidean distance is at most `√2` times it, so the
convergence holds for the Euclidean metric as well. -/
theorem singularLimit_hausdorff (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) (hT₀ : T₀ ∈ Ioo τ T) :
    Tendsto (fun ε ↦ hausdorffEDist ((Icc τ T₀).graphOn (φ ε)) (completedGraph f τ ξ T₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hτ : τ ≤ T₀ := hT₀.1.le
  have hT₀' : T₀ ∈ Ico τ T := ⟨hT₀.1.le, hT₀.2⟩
  have hsub : Icc τ T₀ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hT₀.2⟩
  have hξT : ξ ≤ barrier f ξ T₀ := le_barrier hf hB hτ
  set R := T₀ + barrier f ξ T₀ with hR
  have hτξR : τ + ξ ≤ R := by linarith
  -- the uniform convergence of the arc times on `[τ + ξ, R]`, and the pointwise limit at `T₀`
  have hunif := tendstoUniformlyOn_arcTime hf hB hφ hW
    (fun _ hs ↦ singularLimit_pointwise hf hB hφ hW hs) hT₀ hτξR
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hT₀lim := singularLimit_pointwise hf hB hφ hW (t := T₀) hT₀
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨η, -, hηpos, hηe⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hη : 0 < η := ENNReal.ofReal_pos.mp hηpos
  filter_upwards [hunif (η / 2) (by positivity), hT₀lim.eventually (lt_mem_nhds
    (by linarith : barrier f ξ T₀ - η / 4 < barrier f ξ T₀)), self_mem_nhdsWithin]
    with ε hεu hεT hε
  obtain ⟨hcont, hmono⟩ := scaled_continuousOn_monotoneOn hf hε (hφ ε hε) (hW ε hε) hT₀'
  have hinit : φ ε τ = ξ := (hφ ε hε).init
  have hbT : φ ε T₀ ≤ barrier f ξ T₀ := (hW ε hε).le_barrier hf hB (hsub ⟨hτ, le_rfl⟩)
  have hgap : barrier f ξ T₀ - φ ε T₀ < η / 4 := by linarith
  refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (η / 2)) ?_ ?_).trans
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans hηe.le)
  · -- a graph point `(t, φ ε t)` is the arc point at `r = t + φ ε t`, within `η / 2` of the
    -- barrier's arc point at the same `r`
    rintro _ ⟨t, ht, rfl⟩
    have hrI : t + φ ε t ∈ Icc (τ + ξ) R := by
      refine ⟨?_, ?_⟩
      · have := (hW ε hε t (hsub ht)).1; linarith [ht.1]
      · have := hmono ht ⟨hτ, le_rfl⟩ ht.2; linarith [ht.2]
    refine ⟨_, ⟨t + φ ε t, hrI, rfl⟩, ?_⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA := arcTime_add hτ hcont hmono ht
    have hd := hεu _ hrI
    rw [hA, Real.dist_eq] at hd
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · rw [Real.dist_eq, abs_sub_comm]; exact hd.le
    · rw [Real.dist_eq]
      have : φ ε t - (t + φ ε t - barrierArcTime f τ ξ T₀ (t + φ ε t)) =
          barrierArcTime f τ ξ T₀ (t + φ ε t) - t := by ring
      rw [this]; exact hd.le
  · -- a barrier arc point at `r ≤ T₀ + φ ε T₀` is within `η / 2` of the solution's arc point;
    -- beyond that, of the graph's end point `(T₀, φ ε T₀)`
    rintro _ ⟨r, hrI, rfl⟩
    by_cases hcap : r ≤ T₀ + φ ε T₀
    · have hm := arcTime_mem hτ hcont hcap
      refine ⟨(arcTime τ T₀ (φ ε) r, φ ε (arcTime τ T₀ (φ ε) r)), ⟨_, hm.1, rfl⟩, ?_⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq := arcTime_eq hτ hcont hinit hrI.1 hcap
      have hd := hεu r hrI
      rw [Real.dist_eq] at hd
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
      constructor
      · exact hd.le
      · have : r - barrierArcTime f τ ξ T₀ r - φ ε (arcTime τ T₀ (φ ε) r) =
            arcTime τ T₀ (φ ε) r - barrierArcTime f τ ξ T₀ r := by linarith
        rw [this, abs_sub_comm]; exact hd.le
    · -- `r ∈ (T₀ + φ ε T₀, R]`: here `T₀ - t̄ r ≤ R - r < η / 4`, and the second coordinate is
      -- within `η / 2` of `φ ε T₀`
      refine ⟨(T₀, φ ε T₀), ⟨T₀, ⟨hτ, le_rfl⟩, rfl⟩, ?_⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hBI := barrierArcTime_mem_Icc (f := f) (ξ := ξ) hτ r
      have hL := (barrierArcTime_mono_lipschitz hf hB hτ (f := f) (ξ := ξ) hrI.2).2
      have hRR : barrierArcTime f τ ξ T₀ R = T₀ := by
        refine le_antisymm (barrierArcTime_mem_Icc hτ R).2 ?_
        exact le_csSup (barrierArcTime_bddAbove hτ R) (mem_insert_of_mem τ ⟨⟨hτ, le_rfl⟩, le_rfl⟩)
      rw [hRR] at hL
      have h1 : T₀ - barrierArcTime f τ ξ T₀ r ≤ R - r := by linarith
      have h2 : R - r < η / 4 := by linarith [not_le.mp hcap]
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
      constructor
      · rw [abs_le]; constructor <;> linarith [hBI.2]
      · rw [abs_le]; constructor <;> linarith [not_le.mp hcap, hBI.2]

end TimeMonotoneODEs
