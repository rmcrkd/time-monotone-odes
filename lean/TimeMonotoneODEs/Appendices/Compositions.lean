/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.FastReversion
public import TimeMonotoneODEs.Appendices.LimitZeroPath

/-!
# Compositions in the singular limit

In the singular limit, the graphs of continuous functions of the time and the solution converge, to
the image of the completed graph of the barrier. One example is the scaled derivative of the
solutions of `ε x' = g ε t x`, which is `ε φ'(t) = g ε t (φ t)`. It converges to `0` at the times at
which the barrier is continuous, and to a vertical segment at its jumps.

## Main statements

* `tendstoAttouchWets_image`: images of sets that converge, under maps that converge.
* `singularLimit_comp`: the graphs of `t ↦ F ε (t, φ ε t)` converge, if `F ε` does.
* `singularLimit_scaledDeriv_tendsto`: the scaled derivatives converge to `0` where the solutions
  converge.
* `singularLimit_scaledDeriv`: their graphs converge.
* `singularLimit_scaledDeriv_level`: as functions of the level, they converge uniformly, if the
  barrier is strictly increasing.
* `fastReversion_scaledDeriv`: this in the fast-reversion limit.

## References

* `maths/appendices/h-compositions.md`
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

/-- Let sets `S i` converge to a closed set `A` in Attouch–Wets distance, and let maps `F i`
converge to a continuous map `G`, uniformly on compact sets. Then the images converge, if only
points of a compact set are mapped into any bounded set. -/
theorem tendstoAttouchWets_image {ι X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [ProperSpace Y] {S : ι → Set X} {l : Filter ι} {A : Set X} {F : ι → X → Y} {G : X → Y}
    (hS : TendstoAttouchWets S l A) (hA : IsClosed A) (hne : A.Nonempty)
    (hSne : ∀ᶠ i in l, (S i).Nonempty) (hF : TendstoLocallyUniformly F G l) (hG : Continuous G)
    (hK : ∀ y r, ∃ K, IsCompact K ∧ ∀ᶠ i in l, ∀ q ∈ S i, F i q ∈ closedBall y r → q ∈ K) :
    TendstoAttouchWets (fun i ↦ F i '' S i) l (G '' A) := by
  have hnear (x : X) {δ : ℝ} (hδ : 0 < δ) :
      ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ q ∈ U, dist (G x) (F i q) < δ := by
    obtain ⟨U, hU, h⟩ := Metric.tendstoLocallyUniformly_iff.mp hF (δ / 2) (half_pos hδ) x
    refine ⟨U ∩ G ⁻¹' ball (G x) (δ / 2),
      inter_mem hU (hG.continuousAt (ball_mem_nhds _ (half_pos hδ))), h.mono fun i hi q hq ↦ ?_⟩
    linarith [dist_triangle (G x) (G q) (F i q), hi q hq.1, mem_ball'.mp hq.2]
  refine tendstoAttouchWets_of_forall (hne.image G) (fun _ ⟨p, hp, e⟩ δ hδ ↦ e ▸ ?_) fun y hy ↦ ?_
  · obtain ⟨U, hU, h⟩ := hnear p hδ
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    have hlim := (tendstoLocallyUniformlyOn_univ.mpr hS).tendsto_at (mem_univ p)
    simp only [infDist_zero_of_mem hp] at hlim
    filter_upwards [h, hSne, hlim.eventually (gt_mem_nhds hr)] with i hi hne hd
    obtain ⟨q, hq, hpq⟩ := (infDist_lt_iff hne).mp hd
    exact ⟨F i q, mem_image_of_mem _ hq, hi q (hrU (mem_ball'.mpr hpq))⟩
  · obtain ⟨K, hK, hKS⟩ := hK y 1
    -- near each point of `K`, the images stay away from `y`
    obtain ⟨U, hU, h⟩ : ∃ U ∈ 𝓝 y, ∀ᶠ i in l, ∀ q ∈ S i, q ∈ K → F i q ∉ U := by
      refine hK.induction_on
        (p := fun s ↦ ∃ U ∈ 𝓝 y, ∀ᶠ i in l, ∀ q ∈ S i, q ∈ s → F i q ∉ U) ⟨univ, univ_mem, by simp⟩
        (fun s t hst ⟨U, hU, h⟩ ↦ ⟨U, hU, h.mono fun i hi q hq hqs ↦ hi q hq (hst hqs)⟩)
        (fun s t ⟨U, hU, h⟩ ⟨V, hV, h'⟩ ↦ ⟨U ∩ V, inter_mem hU hV, (h.and h').mono
          fun i hi q hq hqs ↦ hqs.elim (fun hs hF ↦ hi.1 q hq hs hF.1)
            fun ht hF ↦ hi.2 q hq ht hF.2⟩) fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · have hd : 0 < dist (G x) y := dist_pos.mpr fun e ↦ hy ⟨x, hx, e⟩
        obtain ⟨V, hV, h⟩ := hnear x (half_pos hd)
        refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, ball y (dist (G x) y / 2),
          ball_mem_nhds y (half_pos hd), h.mono fun i hi q _ hqV hq ↦ ?_⟩
        linarith [dist_triangle (G x) (F i q) y, hi q hqV, mem_ball.mp hq]
      · have hd : 0 < infDist x A := (hA.notMem_iff_infDist_pos hne).mp hx
        obtain ⟨V, hV, h⟩ := Metric.tendstoLocallyUniformly_iff.mp hS _ (half_pos hd) x
        have hV' : V ∩ ball x (infDist x A / 2) ∈ 𝓝 x :=
          inter_mem hV (ball_mem_nhds x (half_pos hd))
        refine ⟨_, mem_nhdsWithin_of_mem_nhds hV', univ, univ_mem, h.mono fun i hi q hq hqV _ ↦ ?_⟩
        have h1 := hi q hqV.1
        rw [infDist_zero_of_mem hq, Real.dist_eq, sub_zero] at h1
        linarith [le_abs_self (infDist q A), infDist_le_infDist_add_dist (s := A) (x := x) (y := q),
          mem_ball'.mp hqV.2]
    refine ⟨U ∩ closedBall y 1, inter_mem hU (closedBall_mem_nhds y one_pos), ?_⟩
    filter_upwards [h, hKS] with i hi hiK
    exact disjoint_left.mpr fun _ hz ⟨q, hq, e⟩ ↦ hi q hq (hiK q hq (e ▸ hz.2)) (e ▸ hz.1)

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → EReal} {τ ξ : ℝ}

theorem isClosed_completedGraph (ψ : ℝ → EReal) (τ ξ : ℝ) : IsClosed (completedGraph ψ τ ξ) := by
  have h : completedGraph ψ τ ξ = {p : ℝ × ℝ | τ ≤ p.1} ∩ {p | ξ ≤ p.2} ∩
      (⋂ s ∈ Ici τ, {p : ℝ × ℝ | p.1 ≤ s} ∪ {p | ψ s ≤ (p.2 : EReal)}) ∩
        ⋂ s, {p : ℝ × ℝ | s ≤ p.1} ∪ {p | (p.2 : EReal) ≤ ψ s} := by
    ext p
    simp only [completedGraph, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_Ico,
      mem_Ici, and_assoc, or_iff_not_imp_left, not_le, and_imp, gt_iff_lt]
  have hc : Continuous fun p : ℝ × ℝ ↦ (p.2 : EReal) :=
    continuous_coe_real_ereal.comp continuous_snd
  rw [h]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_le continuous_const continuous_fst
  · exact isClosed_le continuous_const continuous_snd
  · exact isClosed_biInter fun s _ ↦
      (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const hc)
  · exact isClosed_iInter fun s ↦
      (isClosed_le continuous_const continuous_fst).union (isClosed_le hc continuous_const)

namespace SingularFamily

/-- The scaled derivative of a solution is the value of its field. -/
theorem mul_derivWithin (h : SingularFamily f τ ξ g φ) {ε : ℝ} (hε : 0 < ε) {t x : ℝ} (ht : τ ≤ t)
    (hx : φ ε t = x) : ε * derivWithin (fun s ↦ (φ ε s).toReal) (Ici τ) t = g ε t x := by
  rw [((h.solution ε hε).deriv t ht x hx).derivWithin (uniqueDiffOn_Ici τ t ht)]
  exact mul_div_cancel₀ _ hε.ne'

theorem nonneg_start (h : SingularFamily f τ ξ g φ) : 0 ≤ f τ ξ := by
  have hlim := (tendstoLocallyUniformlyOn_univ.mpr h.tendsto).tendsto_at (mem_univ (τ, ξ))
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
  have hge : ∀ t ≥ τ, (ξ : EReal) ≤ φ ε t := fun t ht ↦ (h.bounds ε hε t ht).1
  obtain ⟨T, hT, hsol, hcoe⟩ := (h.solution ε hε).exists_isSolution hge le_rfl
    ((h.solution ε hε).init ▸ EReal.coe_ne_top ξ)
  have := hsol.nonneg_start hT fun t ht ↦ EReal.coe_le_coe_iff.mp (hcoe t ht ▸ hge t ht.1)
  have hε : 0 < ε := hε
  simpa [mul_div_cancel₀ _ hε.ne'] using mul_nonneg hε.le this

/-- On the completed graph of the barrier, the field is non-negative. -/
theorem nonneg_of_mem_completedGraph (h : SingularFamily f τ ξ g φ) {t x : ℝ}
    (hx : (t, x) ∈ completedGraph (barrier f ξ) τ ξ) : 0 ≤ f t x := by
  have hf := h.timeMonotone_limit
  refine ge_of_tendsto (((hf.continuous_time x).tendsto t).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin (s := Ioi t) |>.mono fun s hs ↦ ?_)
  exact nonneg_of_le_barrier hf h.nonneg_start (hx.1.trans (le_of_lt hs)) hx.2.1 (hx.2.2.2 s hs)

/-- The completed graph of a finite barrier has a highest point above each time, and the field is
zero there. -/
theorem exists_highest_mem_completedGraph (h : SingularFamily f τ ξ g φ)
    (hfin : ∀ t, barrier f ξ t ≠ ⊤) {t : ℝ} (ht : τ ≤ t) :
    ∃ y, (t, y) ∈ completedGraph (barrier f ξ) τ ξ ∧ f t y ≤ 0 ∧
      ∀ x, (t, x) ∈ completedGraph (barrier f ξ) τ ξ → x ≤ y := by
  have hf := h.timeMonotone_limit
  have hm := monotone_barrier (ξ := ξ) hf
  have hbot (s : ℝ) : barrier f ξ s ≠ ⊥ := ((EReal.bot_lt_coe ξ).trans_le (le_barrier s)).ne'
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : EReal) = Function.rightLim (barrier f ξ) t :=
    ⟨_, EReal.coe_toReal ((hm.rightLim_le (lt_add_one t)).trans_lt (hfin _).lt_top).ne
      ((hbot t).bot_lt.trans_le (hm.le_rightLim le_rfl)).ne'⟩
  have hlim : Tendsto (fun s ↦ (barrier f ξ s).toReal) (𝓝[>] t) (𝓝 y) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top y) (EReal.coe_ne_bot y)).comp
      (hy ▸ hm.tendsto_rightLim t)
  refine ⟨y, ⟨ht, EReal.coe_le_coe_iff.mp (hy ▸ (le_barrier t).trans (hm.le_rightLim le_rfl)),
    fun s hs ↦ hy ▸ hm.le_rightLim hs.2.le, fun s hs ↦ hy ▸ hm.rightLim_le hs⟩, ?_, fun x hx ↦ ?_⟩
  · refine le_of_tendsto (((hf.continuous_level t).tendsto y).comp hlim)
      (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    have hs : t < s := hs
    exact (hf.mono _ hs.le).trans_eq (eq_zero_of_barrier_eq hf h.nonneg_start (ht.trans hs.le)
      (EReal.coe_toReal (hfin s) (hbot s)).symm)
  · refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    exact EReal.coe_le_coe_iff.mp ((hx.2.2.2 s hs).trans_eq
      (EReal.coe_toReal (hfin s) (hbot s)).symm)

/-- At a time at which the barrier is continuous, the completed graph has one point, and the field
is zero there. -/
theorem eq_zero_of_mem_completedGraph (h : SingularFamily f τ ξ g φ) {t x : ℝ} (ht : τ < t)
    (hc : ContinuousAt (barrier f ξ) t) (hx : (t, x) ∈ completedGraph (barrier f ξ) τ ξ) :
    f t x = 0 := by
  refine eq_zero_of_barrier_eq h.timeMonotone_limit h.nonneg_start ht.le (le_antisymm ?_ ?_)
  · refine le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs using hx.2.2.1 s ⟨hs.1.le, hs.2⟩
  · exact ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi t)))
      (eventually_mem_nhdsWithin.mono hx.2.2.2)

end SingularFamily

/-- **The scaled derivative at a time.** Where the solutions converge to a finite barrier, their
scaled derivatives converge to `0`. -/
theorem singularLimit_scaledDeriv_tendsto (h : SingularFamily f τ ξ g φ) {t : ℝ} (ht : τ ≤ t)
    (hlim : Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t))) (hfin : barrier f ξ t ≠ ⊤) :
    Tendsto (fun ε ↦ ε * derivWithin (fun s ↦ (φ ε s).toReal) (Ici τ) t) (𝓝[>] 0) (𝓝 0) := by
  have hf := h.timeMonotone_limit
  have hbot : barrier f ξ t ≠ ⊥ := ((EReal.bot_lt_coe ξ).trans_le (le_barrier t)).ne'
  have hx := (EReal.coe_toReal hfin hbot).symm
  have hg := h.tendsto.tendsto_comp (x := (t, (barrier f ξ t).toReal)) hf.continuous.continuousAt
    (tendsto_const_nhds.prodMk_nhds ((EReal.tendsto_toReal hfin hbot).comp hlim))
  rw [Function.uncurry_apply_pair, eq_zero_of_barrier_eq hf h.nonneg_start ht hx] at hg
  refine hg.congr' ?_
  filter_upwards [hlim.eventually_lt_const hfin.lt_top, self_mem_nhdsWithin] with ε hε hε0
  exact (h.mul_derivWithin hε0 ht (EReal.coe_toReal hε.ne
    ((EReal.bot_lt_coe ξ).trans_le (h.bounds ε hε0 t ht).1).ne').symm).symm

/-- **Compositions.** Let the graphs of the solutions converge, let the barrier be finite, and let
continuous functions `F ε` of the time and the level converge, uniformly on compact sets. Then the
graphs of `t ↦ F ε (t, φ ε t)` converge in Attouch–Wets distance, to the image of the completed
graph. -/
theorem singularLimit_comp {Y : Type*} [MetricSpace Y] [ProperSpace Y] {F : ℝ → ℝ × ℝ → Y}
    {F₀ : ℝ × ℝ → Y} (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    (hfin : ∀ t, barrier f ξ t ≠ ⊤) (hF : TendstoLocallyUniformly F F₀ (𝓝[>] 0))
    (hF₀ : Continuous F₀) :
    TendstoAttouchWets (fun ε ↦ (fun p ↦ (p.1, F ε p)) '' graph (φ ε) τ) (𝓝[>] 0)
      ((fun p ↦ (p.1, F₀ p)) '' completedGraph (barrier f ξ) τ ξ) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hinit : ∀ᶠ ε in 𝓝[>] 0, φ ε τ = ξ := hε.mono fun ε hε ↦ (h.solution ε hε).init
  have hF' : TendstoLocallyUniformly (fun ε (p : ℝ × ℝ) ↦ (p.1, F ε p)) (fun p ↦ (p.1, F₀ p))
      (𝓝[>] 0) := Metric.tendstoLocallyUniformly_iff.mpr fun c hc p ↦ by
    obtain ⟨U, hU, h⟩ := Metric.tendstoLocallyUniformly_iff.mp hF c hc p
    exact ⟨U, hU, h.mono fun ε hε q hq ↦ by simpa [Prod.dist_eq, hc] using hε q hq⟩
  refine tendstoAttouchWets_image hG (isClosed_completedGraph _ τ ξ)
    ⟨(τ, ξ), le_rfl, le_rfl, fun s hs ↦ absurd hs.2 hs.1.not_gt, fun s _ ↦ le_barrier s⟩
    (hinit.mono fun ε hε ↦ ⟨(τ, ξ), le_rfl, hε⟩) hF' (continuous_fst.prodMk hF₀) fun y r ↦ ?_
  -- up to a given time, the solutions are bounded
  obtain ⟨T, hT, hrT⟩ : ∃ T ≥ τ, y.1 + r ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨X, hX, -⟩ := EReal.lt_iff_exists_real_btwn.mp (hfin (T + 1)).lt_top
  refine ⟨Icc (τ, ξ) (T, X), isCompact_Icc, ?_⟩
  filter_upwards [hε, eventually_lt_of_graph hinit (hε.mono fun ε hε ↦ h.monotoneOn hε)
    (monotone_barrier h.timeMonotone_limit) le_barrier hG hT (lt_add_one T) hX]
    with ε hε hεX q hq hqy
  have hqT : q.1 ≤ T := by
    have h : |q.1 - y.1| ≤ r := (le_max_left _ _).trans (mem_closedBall.mp hqy)
    linarith [(abs_le.mp h).2]
  have h1 := (h.bounds ε hε q.1 hq.1).1
  have h2 := (h.monotoneOn hε hq.1 hT hqT).trans hεX.le
  rw [hq.2, EReal.coe_le_coe_iff] at h1 h2
  exact ⟨⟨hq.1, h1⟩, hqT, h2⟩

/-- **The scaled derivative.** Let the graphs of the solutions converge, and let the barrier be
finite. Then the graphs of the scaled derivatives converge in Attouch–Wets distance. In the limit,
above each time `t` is the segment from `0` up to the greatest value of `f t ·` on the vertical
segment of the completed graph. -/
theorem singularLimit_scaledDeriv (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    (hfin : ∀ t, barrier f ξ t ≠ ⊤) :
    TendstoAttouchWets
      (fun ε ↦ {p : ℝ × ℝ | τ ≤ p.1 ∧ φ ε p.1 ≠ ⊤ ∧
        p.2 = ε * derivWithin (fun s ↦ (φ ε s).toReal) (Ici τ) p.1}) (𝓝[>] 0)
      {p | 0 ≤ p.2 ∧ ∃ x, (p.1, x) ∈ completedGraph (barrier f ξ) τ ξ ∧ p.2 ≤ f p.1 x} := by
  have hf := h.timeMonotone_limit
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  -- both sides are images of the graphs, under the fields
  have h₁ {ε : ℝ} (hε : 0 < ε) : {p : ℝ × ℝ | τ ≤ p.1 ∧ φ ε p.1 ≠ ⊤ ∧
      p.2 = ε * derivWithin (fun s ↦ (φ ε s).toReal) (Ici τ) p.1} =
        (fun p ↦ (p.1, g ε p.1 p.2)) '' graph (φ ε) τ := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨ht, htop, hy⟩
      have hx : φ ε t = (φ ε t).toReal := (EReal.coe_toReal htop
        ((EReal.bot_lt_coe ξ).trans_le (h.bounds ε hε t ht).1).ne').symm
      exact ⟨(t, (φ ε t).toReal), ⟨ht, hx⟩,
        Prod.ext rfl (hy.trans (h.mul_derivWithin hε ht hx)).symm⟩
    · rintro ⟨⟨s, x⟩, ⟨hs, hx⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e
      have hx : φ ε s = x := hx
      exact ⟨hs, hx ▸ EReal.coe_ne_top x, (h.mul_derivWithin hε hs hx).symm⟩
  have h₂ : {p : ℝ × ℝ | 0 ≤ p.2 ∧ ∃ x, (p.1, x) ∈ completedGraph (barrier f ξ) τ ξ ∧
      p.2 ≤ f p.1 x} = (fun p ↦ (p.1, f p.1 p.2)) '' completedGraph (barrier f ξ) τ ξ := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨hy, x, hx, hyx⟩
      obtain ⟨z, hz, hfz, hmax⟩ := h.exists_highest_mem_completedGraph hfin hx.1
      obtain ⟨u, hu, e⟩ := intermediate_value_Icc' (hmax x hx) (hf.continuous_level t).continuousOn
        ⟨hfz.trans hy, hyx⟩
      exact ⟨(t, u), ⟨hx.1, hx.2.1.trans hu.1, fun s hs ↦ (hx.2.2.1 s hs).trans
        (EReal.coe_le_coe_iff.mpr hu.1), fun s hs ↦ (EReal.coe_le_coe_iff.mpr hu.2).trans
          (hz.2.2.2 s hs)⟩, Prod.ext rfl e⟩
    · rintro ⟨⟨s, x⟩, hx, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e
      exact ⟨h.nonneg_of_mem_completedGraph hx, x, hx, le_rfl⟩
  have key := singularLimit_comp h hG hfin h.tendsto hf.continuous
  rw [h₂]
  intro u hu x
  obtain ⟨t, ht, h⟩ := key u hu x
  exact ⟨t, ht, (h.and hε).mono fun ε ⟨h, hε⟩ ↦ by simpa only [h₁ hε, Function.uncurry_def] using h⟩

/-- A path that is continuous and non-decreasing is at the level `x` at its first time there. -/
theorem apply_firstTime {ψ : ℝ → EReal} (hc : ContinuousOn ψ (Ici τ)) (hm : MonotoneOn ψ (Ici τ))
    (hi : ψ τ = ξ) {x t : ℝ} (hx : ξ ≤ x) (ht : τ ≤ t) (hxt : (x : EReal) ≤ ψ t) :
    ψ (firstTime ψ τ x) = x := by
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht (hc.mono Icc_subset_Ici_self)
    ⟨hi.trans_le (EReal.coe_le_coe_iff.mpr hx), hxt⟩
  have hcl : IsClosed (Ici τ ∩ ψ ⁻¹' Ici (x : EReal)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hmem := hcl.csInf_mem ⟨t, ht, hxt⟩ ⟨τ, fun s hs ↦ hs.1⟩
  exact le_antisymm (e ▸ hm hmem.1 hs.1 (firstTime_le hs.1 e.ge)) hmem.2

/-- **The scaled derivative as a function of the level.** Let the graphs of the solutions converge,
and let the barrier be strictly increasing as long as it is finite. Then the scaled derivatives at
the first time at the level `x` converge to the value of `f` at the level `x` and the first time of
the barrier there, uniformly on `[ξ, X]` for every level `X` that the barrier passes. -/
theorem singularLimit_scaledDeriv_level (h : SingularFamily f τ ξ g φ)
    (hG : TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ))
    (hs : StrictMonoOn (barrier f ξ) {t | τ ≤ t ∧ barrier f ξ t ≠ ⊤}) {X : ℝ}
    (hX : ∃ t ≥ τ, (X : EReal) < barrier f ξ t) :
    TendstoUniformlyOn
      (fun ε x ↦ ε * derivWithin (fun s ↦ (φ ε s).toReal) (Ici τ) (firstTime (φ ε) τ x))
      (fun x ↦ f (firstTime (barrier f ξ) τ x) x) (𝓝[>] 0) (Icc ξ X) := by
  have hf := h.timeMonotone_limit
  have hmono := monotone_barrier (ξ := ξ) hf
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hinit : ∀ᶠ ε in 𝓝[>] 0, φ ε τ = ξ := hε.mono fun ε hε ↦ (h.solution ε hε).init
  have hm : ∀ᶠ ε in 𝓝[>] 0, MonotoneOn (φ ε) (Ici τ) := hε.mono fun ε hε ↦ h.monotoneOn hε
  obtain ⟨T, hT, hXT⟩ := hX
  have hK : IsCompact (Icc (τ, ξ) (T + 1, X)) := isCompact_Icc
  rw [Metric.tendstoUniformlyOn_iff]
  intro c hc
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuous.continuousOn) (c / 2) (half_pos hc)
  filter_upwards [hε, hinit, hm, eventually_gt_of_graph hinit hm hmono hG hT (lt_add_one T) hXT,
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_firstTime hinit hm hmono le_barrier hG hs ⟨T, hT, hXT⟩) δ hδ,
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp h.tendsto _ hK) (c / 2) (half_pos hc)]
    with ε hε hi hm hXε hδε hcε x hx
  have hT1 : τ ≤ T + 1 := (show τ ≤ T from hT).trans (lt_add_one T).le
  have hxT := (EReal.coe_le_coe_iff.mpr hx.2).trans hXT.le
  have hxε := (EReal.coe_le_coe_iff.mpr hx.2).trans hXε.le
  have h₁ : (firstTime (barrier f ξ) τ x, x) ∈ Icc (τ, ξ) (T + 1, X) :=
    ⟨⟨le_firstTime_self ⟨T, hT, hxT⟩, hx.1⟩, (firstTime_le hT hxT).trans (lt_add_one T).le, hx.2⟩
  have h₂ : (firstTime (φ ε) τ x, x) ∈ Icc (τ, ξ) (T + 1, X) :=
    ⟨⟨le_firstTime_self ⟨T + 1, hT1, hxε⟩, hx.1⟩, firstTime_le hT1 hxε, hx.2⟩
  rw [h.mul_derivWithin hε h₂.1.1
    (apply_firstTime (h.solution ε hε).continuousOn hm hi hx.1 hT1 hxε)]
  have h₃ := hfδ _ h₁ _ h₂ (by simpa [Prod.dist_eq, hδ] using hδε x hx)
  have h₄ := hcε _ h₂
  simp only [Function.uncurry_apply_pair] at h₃ h₄
  linarith [dist_triangle (f (firstTime (barrier f ξ) τ x) x) (f (firstTime (φ ε) τ x) x)
    (g ε (firstTime (φ ε) τ x) x)]

/-- **The scaled variance.** In the fast-reversion limit, `φ' / a` at the first time at the level
`x` tends to the amount by which `y - γ w y` is below its running maximum at `x`, uniformly on
compact sets. -/
theorem fastReversion_scaledDeriv {w : ℝ → ℝ} {γ v : ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    (hv : 0 ≤ v) {φ : ℝ → ℝ → EReal}
    (hφ : ∀ a > 0, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 (φ a))
    (hge : v = 0 → ∀ a > 0, ∀ t ≥ 0, 0 ≤ φ a t) (X : ℝ) :
    TendstoUniformlyOn
      (fun a x ↦ derivWithin (fun s ↦ (φ a s).toReal) (Ici 0) (firstTime (φ a) 0 x) / a)
      (fun x ↦ sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) - (x - γ * w x)) atTop (Icc 0 X) := by
  have hf := timeMonotone_reversionField (γ := γ) hw
  have hs := strictInTime_reversionField (γ := γ) (w := w)
  rcases lt_or_ge X 0 with hX | hX
  · simp [Icc_eq_empty hX.not_ge, tendstoUniformlyOn_empty]
  obtain ⟨m, hm⟩ := bddAbove_image_reversion (γ := γ) hw X
  have h := singularFamily_reversion hw hw0 hv hφ hge
  have hlim := singularLimit_scaledDeriv_level (X := X) h
    (singularLimit_graph_of_barriers h (hs.strictBarrierEqRightLim hf))
    (hs.strictMonoOn_barrier hf fun t ht ↦ by simpa [reversionField, hw0] using ht)
    ⟨max 0 (m + 1), le_max_left _ _, lt_barrier_reversionField hw hX fun y hy ↦
      ((hm (mem_image_of_mem _ hy)).trans_lt (lt_add_one m)).trans_le (le_max_right _ _)⟩
  replace hlim := hlim.congr_right
    (g := fun x ↦ sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) - (x - γ * w x)) fun x hx ↦ by
      simp only [firstTime_barrier_reversionField hw hw0 hx.1, reversionField]
      ring
  intro u hu
  simpa only [inv_inv, div_eq_inv_mul] using tendsto_inv_atTop_nhdsGT_zero.eventually (hlim u hu)

end TimeMonotoneODEs
