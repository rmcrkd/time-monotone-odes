/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.SingularLimit.Graph
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# (Z) and (C) are jointly sharp

Together, (Z) and (C) say that the region `{f ≤ 0}` is the closure of `{f < 0}`. This holds exactly
when the region is stable: for all fields `g ε → f`, the regions `{g ε ≤ 0}` converge to it.

## Main statements

* `zeroPathEqEssLimsup_and_iff_closure`: (Z) and (C) as a closure.
* `zeroPathEqEssLimsup_and_iff_stable`: (Z) and (C) as stability of the region.
* `tendstoAttouchWets_nonpos`: the regions converge in Attouch–Wets distance.

## References

* `maths/3-singular-limit.md`, Theorem 2′
-/

@[expose] public section

open Set Filter Topology Metric Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}

/-- The closure of the region `{f < 0}` is in the region `{f ≤ 0}`, which is closed. -/
theorem closure_neg_subset (hf : TimeMonotone f) :
    closure {p : ℝ × ℝ | f p.1 p.2 < 0} ⊆ {p | f p.1 p.2 ≤ 0} :=
  closure_minimal (fun p (hp : f p.1 p.2 < 0) ↦ hp.le)
    (isClosed_le hf.continuous continuous_const)

/-- **(Z) and (C) as a closure.** Both hold exactly when the region `{f ≤ 0}` is the closure of
`{f < 0}`. -/
theorem zeroPathEqEssLimsup_and_iff_closure (hf : TimeMonotone f) :
    ZeroPathEqEssLimsup f ∧ EssLimsupEqLimsupStrict f ↔
      {p : ℝ × ℝ | f p.1 p.2 ≤ 0} = closure {p | f p.1 p.2 < 0} := by
  constructor
  · rintro ⟨hZ, hC⟩
    refine Subset.antisymm (fun p hp ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_)
      (closure_neg_subset hf)
    have hlt : ((p.1 - δ / 2 : ℝ) : EReal) < limsup (strictZeroPath f) (𝓝 p.2) := by
      rw [← hC, ← hZ]
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (le_zeroPath hp)
    obtain ⟨y, hy, hyb⟩ := ((frequently_lt_of_lt_limsup (h := hlt)).and_eventually
      (ball_mem_nhds p.2 hδ)).exists
    refine ⟨(p.1 - δ / 2, y), (lt_strictZeroPath_iff hf).mp hy, ?_⟩
    rw [Prod.dist_eq, dist_comm p.2]
    refine max_lt ?_ hyb
    rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (by linarith)]
    linarith
  · intro h
    have hle (x : ℝ) : zeroPath f x ≤ limsup (strictZeroPath f) (𝓝 x) := by
      refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨s, hcs, hs⟩ := EReal.lt_iff_exists_real_btwn.mp hc
      obtain ⟨t, hst, ht⟩ := EReal.lt_iff_exists_real_btwn.mp hs
      refine hcs.trans_le (le_limsup_of_frequently_le (frequently_iff.mpr fun {U} hU ↦ ?_))
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hU
      have hp : (t, x) ∈ closure {p : ℝ × ℝ | f p.1 p.2 < 0} := h ▸ (le_zeroPath_iff hf).mp ht.le
      obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (min δ (t - s))
        (lt_min hδ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hst)))
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hpq
      have hsq : s ≤ q.1 := by linarith [hpq.1.2, min_le_right δ (t - s)]
      exact ⟨q.2, hb (by rw [mem_ball']; exact hpq.2.trans_le (min_le_left _ _)),
        ((lt_strictZeroPath_iff hf).mpr ((hf.mono q.2 hsq).trans_lt hq)).le⟩
    have h₁ (x : ℝ) := limsup_le_essLimsup_le hf x
    exact ⟨fun x ↦ le_antisymm ((hle x).trans (h₁ x).1) (h₁ x).2,
      fun x ↦ le_antisymm ((h₁ x).2.trans (hle x)) (h₁ x).1⟩

/-- **(Z) and (C) are jointly sharp.** Both hold exactly when the region `{f ≤ 0}` is stable: for
all time-monotone fields `g ε → f`, each of its points is a limit of points with `g ε ≤ 0`. -/
theorem zeroPathEqEssLimsup_and_iff_stable (hf : TimeMonotone f) :
    ZeroPathEqEssLimsup f ∧ EssLimsupEqLimsupStrict f ↔
      ∀ g : ℝ → ℝ → ℝ → ℝ, (∀ ε > 0, TimeMonotone (g ε)) →
        TendstoLocallyUniformly (fun ε ↦ uncurry (g ε)) (uncurry f) (𝓝[>] 0) →
          ∀ p ∈ {p : ℝ × ℝ | f p.1 p.2 ≤ 0}, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
            ∃ q ∈ {q : ℝ × ℝ | g ε q.1 q.2 ≤ 0}, dist p q < δ := by
  rw [zeroPathEqEssLimsup_and_iff_closure hf]
  constructor
  · intro h g _ hg p hp δ hδ
    obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp (h ▸ hp) δ hδ
    have hlim := (tendstoLocallyUniformlyOn_univ.mpr hg).tendsto_at (mem_univ q)
    exact (hlim.eventually (gt_mem_nhds (show uncurry f q < 0 from hq))).mono
      fun ε hε ↦ ⟨q, le_of_lt hε, hpq⟩
  · refine fun h ↦ Subset.antisymm (fun p hp ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_)
      (closure_neg_subset hf)
    -- a point with `f + ε ≤ 0` has `f < 0`
    have hg : TendstoLocallyUniformly (fun ε ↦ uncurry fun t x ↦ f t x + ε) (uncurry f)
        (𝓝[>] 0) := by
      refine Metric.tendstoLocallyUniformly_iff.mpr fun η hη p ↦ ⟨univ, univ_mem, ?_⟩
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) η hη]
        with ε hε q _
      simpa [uncurry, Real.dist_eq] using hε
    obtain ⟨ε, ⟨q, hq, hpq⟩, hε⟩ := ((h (fun ε t x ↦ f t x + ε) (fun ε _ ↦
      ⟨hf.continuous.add continuous_const, fun _ _ hst x ↦ add_le_add_left (hf.mono x hst) ε⟩)
      hg p hp δ hδ).and self_mem_nhdsWithin).exists
    exact ⟨q, show f q.1 q.2 < 0 from (lt_add_of_pos_right _ hε).trans_le hq, hpq⟩

/-- Under (Z) and (C), if the region is not empty, the regions `{g ε ≤ 0}` converge to `{f ≤ 0}` in
Attouch–Wets distance. That no other point is a limit of their points needs neither condition. -/
theorem tendstoAttouchWets_nonpos (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (hne : {p : ℝ × ℝ | f p.1 p.2 ≤ 0}.Nonempty)
    (hgm : ∀ ε > 0, TimeMonotone (g ε))
    (hg : TendstoLocallyUniformly (fun ε ↦ uncurry (g ε)) (uncurry f) (𝓝[>] 0)) :
    TendstoAttouchWets (fun ε ↦ {p : ℝ × ℝ | g ε p.1 p.2 ≤ 0}) (𝓝[>] 0) {p | f p.1 p.2 ≤ 0} := by
  refine tendstoAttouchWets_of_forall hne
    ((zeroPathEqEssLimsup_and_iff_stable hf).mp ⟨hZ, hC⟩ g hgm hg) fun p hp ↦ ?_
  have hp : 0 < uncurry f p := not_le.mp hp
  obtain ⟨V, hV, hev⟩ := Metric.tendstoLocallyUniformly_iff.mp hg _ (half_pos hp) p
  refine ⟨_, inter_mem hV (hf.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))),
    hev.mono fun ε hε ↦ disjoint_left.mpr fun q hq (hq' : uncurry (g ε) q ≤ 0) ↦ ?_⟩
  have h₁ := hε q hq.1
  rw [Real.dist_eq, abs_lt] at h₁
  linarith [h₁.2, show uncurry f p / 2 < uncurry f q from hq.2]

end TimeMonotoneODEs
