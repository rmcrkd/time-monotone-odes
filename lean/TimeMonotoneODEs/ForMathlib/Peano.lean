/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Crossing

/-!
# Peano's existence theorem for scalar equations

Peano's theorem is not yet in Mathlib; a proof is under review there (Mathlib pull request #42148).
Once it is available, this file will use it, and keep only what it does not give.

Until then, this file proves the theorem for `y' = G (t, y)` with `G` a continuous scalar field,
bounded on `[a, b] × ℝ`. The solution is the limit, from above, of solutions of fields that are
Lipschitz in the level.

## Main statements

* `exists_solution_of_bounded`: a solution on `[a, b]` from every start. It is the limit of strict
  supersolutions, so it is the largest solution; the statement keeps what the applications need.
* `exists_solution_le_const`, `exists_solution_ge_const`: a solution that stays below a level at
  which `G ≤ 0`, or above a level at which `G ≥ 0`; `exists_solution_mem_Icc`: both at once.
* `exists_solution_le_integral_inv`: if `G t y ≥ k y` with `1 / k` integrable, some solution rises
  at least as fast as separation of variables says, also where `k` vanishes.
* `exists_solution_through`: a solution on `[a, b]` through a point at any time of `[a, b]`.

## Implementation notes

* `exists_lipschitz_approx`: averages of `G` over short intervals of levels are Lipschitz in the
  level, and close to `G` where `G` is uniformly continuous;
* `exists_solution_of_lipschitz`: a field that is Lipschitz in the level and bounded has a solution
  (the Picard–Lindelöf theorem of Mathlib);
* `le_of_hasDerivWithinAt_of_lipschitz`: comparison for a field that is Lipschitz in the level, so
  that decreasing approximations have decreasing, hence convergent, solutions;
* `hasDerivWithinAt_of_tendsto`: the pointwise limit of the solutions solves `y' = G (t, y)`, by
  dominated convergence in the integral equation.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function
open scoped NNReal

namespace TimeMonotoneODEs

variable {G : ℝ → ℝ → ℝ}

/-- Comparison for a field `G` that is `K`-Lipschitz in the level: a subsolution `u` that starts at
or below a supersolution `v` stays at or below it. -/
theorem le_of_hasDerivWithinAt_of_lipschitz {K : ℝ}
    (hG : ∀ t y z, |G t y - G t z| ≤ K * |y - z|)
    {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (v' t) (Icc a b) t)
    (hsub : ∀ t ∈ Icc a b, u' t ≤ G t (u t)) (hsuper : ∀ t ∈ Icc a b, G t (v t) ≤ v' t)
    (ha : u a ≤ v a) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) : u t₁ ≤ v t₁ := by
  by_contra hcon
  have hw : ContinuousOn (fun t ↦ v t - u t) (Icc a b) := fun t ht ↦
    ((hv t ht).sub (hu t ht)).continuousWithinAt
  -- the last time `r` before `t₁` at which `u = v`; after it `u > v`
  obtain ⟨r, hr, hr0, hafter⟩ := exists_last_crossing (hw.mono (Icc_subset_Icc_right ht₁.2))
    (by linarith) (by linarith) ht₁.1
  have hsub' : Icc r t₁ ⊆ Icc a b := Icc_subset_Icc hr.1 ht₁.2
  -- on `[r, t₁]`, `w = u - v ≥ 0` and `w' ≤ K w`, so Grönwall gives `w ≤ 0`
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := fun t ↦ u t - v t)
    (f' := fun t ↦ u' t - v' t) (δ := 0) (K := K) (ε := 0)
    (fun t ht ↦ ((hu t (hsub' ht)).sub (hv t (hsub' ht))).continuousWithinAt.mono hsub')
    (fun t ht ρ hρ ↦ by
      have hd := ((hu t (hsub' (Ico_subset_Icc_self ht))).sub
        (hv t (hsub' (Ico_subset_Icc_self ht))))
      refine (hd.mono_of_mem_nhdsWithin ?_).liminf_right_slope_le hρ
      exact Icc_mem_nhdsGE_of_mem ⟨(hr.1.trans ht.1), ht.2.trans_le ht₁.2⟩)
    (by linarith)
    (fun t ht ↦ by
      have ht' : t ∈ Icc a b := hsub' (Ico_subset_Icc_self ht)
      have hnn : 0 ≤ u t - v t := by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h]; linarith
        · linarith [hafter t ⟨h, ht.2.le⟩]
      have hK := hG t (u t) (v t)
      rw [abs_of_nonneg hnn] at hK
      linarith [hsub t ht', hsuper t ht', le_abs_self (G t (u t) - G t (v t))])
    t₁ ⟨hr.2.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  linarith [hafter t₁ ⟨hr.2, le_rfl⟩]

/-- A continuous field that is `K`-Lipschitz in the level and bounded by `L` on `[τ, T] × ℝ` has a
solution on `[τ, T]` from every start: the Picard–Lindelöf theorem. -/
theorem exists_solution_of_lipschitz (hG : Continuous (uncurry G)) {K L τ T : ℝ}
    (hK : ∀ t y z, |G t y - G t z| ≤ K * |y - z|) (hL : ∀ t ∈ Icc τ T, ∀ y, |G t y| ≤ L)
    (hτT : τ ≤ T) (ξ : ℝ) :
    ∃ φ : ℝ → ℝ, φ τ = ξ ∧ ∀ t ∈ Icc τ T, HasDerivWithinAt φ (G t (φ t)) (Icc τ T) t := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL τ ⟨le_rfl, hτT⟩ 0)
  have hpl : IsPicardLindelof G (⟨τ, le_rfl, hτT⟩ : Icc τ T) ξ
      (L * (T - τ)).toNNReal 0 L.toNNReal K.toNNReal :=
    { lipschitzOnWith := fun t _ ↦ (LipschitzWith.of_dist_le' fun y z ↦ by
        simpa [Real.dist_eq] using hK t y z).lipschitzOnWith
      continuousOn := fun y _ ↦
        (hG.comp (continuous_id.prodMk continuous_const)).continuousOn
      norm_le := fun t ht y _ ↦ by
        rw [Real.norm_eq_abs, Real.coe_toNNReal _ hL0]; exact hL t ht y
      mul_max_le := by
        rw [Real.coe_toNNReal _ hL0, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _
          (mul_nonneg hL0 (by linarith)), sub_self, max_eq_left (by linarith)] }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The limit of solutions of fields `Gₙ` that converge uniformly to `G`, and are bounded by `L`,
solves `y' = G (t, y)`. -/
theorem hasDerivWithinAt_of_tendsto (hG : Continuous (uncurry G)) {Gs : ℕ → ℝ → ℝ → ℝ}
    (hGs : ∀ n, Continuous (uncurry (Gs n))) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n t y, |Gs n t y - G t y| ≤ ε n) {τ T ξ L : ℝ}
    (hL : ∀ n, ∀ t ∈ Icc τ T, ∀ y, |Gs n t y| ≤ L) {φs : ℕ → ℝ → ℝ}
    (hinit : ∀ n, φs n τ = ξ)
    (hφs : ∀ n, ∀ t ∈ Icc τ T, HasDerivWithinAt (φs n) (Gs n t (φs n t)) (Icc τ T) t)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc τ T, Tendsto (fun n ↦ φs n t) atTop (𝓝 (φ t))) :
    ∀ t ∈ Icc τ T, HasDerivWithinAt φ (G t (φ t)) (Icc τ T) t := by
  have hcont : ∀ n, ContinuousOn (φs n) (Icc τ T) := fun n t ht ↦
    (hφs n t ht).continuousWithinAt
  have hcomp : ∀ n, ContinuousOn (fun s ↦ Gs n s (φs n s)) (Icc τ T) := fun n ↦
    (hGs n).comp_continuousOn (continuousOn_id.prodMk (hcont n))
  -- the solutions are `L`-Lipschitz, so the limit is too, and it is continuous
  have hlip : ∀ s ∈ Icc τ T, ∀ t ∈ Icc τ T, |φ t - φ s| ≤ L * |t - s| := by
    intro s hs t ht
    refine le_of_tendsto (((hφ t ht).sub (hφ s hs)).abs) (Eventually.of_forall fun n ↦ ?_)
    simpa [Real.norm_eq_abs] using (convex_Icc τ T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hφs n) (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hL n u hu _) hs ht
  have hφc : ContinuousOn φ (Icc τ T) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨e / (|L| + 1), by positivity, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    calc |φ s - φ t| ≤ L * |s - t| := hlip t ht s hs
      _ ≤ (|L| + 1) * |s - t| := by gcongr; linarith [le_abs_self L]
      _ < (|L| + 1) * (e / (|L| + 1)) := by gcongr
      _ = e := by field_simp
  -- the integral equation for `φ`, as the limit of those for the `φs n`
  have hint : ∀ t ∈ Icc τ T, φ t = ODE.picard G τ ξ φ t := by
    intro t ht
    have hsub : Icc τ t ⊆ Icc τ T := Icc_subset_Icc_right ht.2
    have heq : ∀ n, φs n t = ξ + ∫ s in τ..t, Gs n s (φs n s) := by
      intro n
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hcont n).mono hsub)
        (fun s hs ↦ ((hφs n s (hsub (Ioo_subset_Icc_self hs))).mono hsub).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)) (((hcomp n).mono hsub).intervalIntegrable_of_Icc ht.1),
        hinit n]
      ring
    have hlim : Tendsto (fun n ↦ ∫ s in τ..t, Gs n s (φs n s)) atTop
        (𝓝 (∫ s in τ..t, G s (φ s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
        intervalIntegrable_const ?_
      · rw [uIoc_of_le ht.1]
        exact ((hcomp n).mono (Ioc_subset_Icc_self.trans hsub)).aestronglyMeasurable
          measurableSet_Ioc
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        rw [Real.norm_eq_abs]
        exact hL n s (hsub (Ioc_subset_Icc_self hs)) _
      · refine Eventually.of_forall fun s hs ↦ ?_
        rw [uIoc_of_le ht.1] at hs
        have hs' := hsub (Ioc_subset_Icc_self hs)
        -- `Gs n s (φs n s) = G s (φs n s) + (Gs n - G) s (φs n s)`, and the second term vanishes
        have h1 : Tendsto (fun n ↦ G s (φs n s)) atTop (𝓝 (G s (φ s))) :=
          (hG.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp (hφ s hs')
        have h2 : Tendsto (fun n ↦ Gs n s (φs n s) - G s (φs n s)) atTop (𝓝 0) :=
          squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hclose n s _) hε
        simpa using h1.add h2
    have := (hφ t ht).congr heq
    rw [ODE.picard_apply]
    exact tendsto_nhds_unique this (tendsto_const_nhds.add hlim)
  -- so `φ` solves the equation, by the fundamental theorem of calculus
  intro t ht
  exact (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, ht.1.trans ht.2⟩
    hG.continuousOn hφc (fun _ _ ↦ mem_univ _) ξ ht).congr_of_mem hint ht

/-- A bounded and uniformly continuous field `G` has approximations from above, between `G + ε` and
`G + 2 ε`, that are Lipschitz in the level: averages of `G` over short intervals of levels. -/
theorem exists_lipschitz_approx (hG : UniformContinuous (uncurry G)) {L : ℝ}
    (hL : ∀ t y, |G t y| ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : ℝ → ℝ → ℝ) (K : ℝ), Continuous (uncurry H) ∧
      (∀ t y z, |H t y - H t z| ≤ K * |y - z|) ∧
        ∀ t y, G t y + ε ≤ H t y ∧ H t y ≤ G t y + 2 * ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hG (ε / 2) (by positivity)
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  have hGt : ∀ t, Continuous (G t) := fun t ↦
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hii : ∀ t y z, IntervalIntegrable (G t) volume y z := fun t y z ↦
    (hGt t).intervalIntegrable y z
  have hP : Continuous fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G p.1 s :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hG.continuous
  have hbound : ∀ t y z, |∫ s in y..z, G t s| ≤ L * |z - y| := fun t y z ↦ by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := G t) (a := y) (b := z) (C := L) fun s _ ↦ hL t s
  refine ⟨fun t y ↦ r⁻¹ * (∫ s in y..y + r, G t s) + 3 / 2 * ε, r⁻¹ * (2 * L), ?_, ?_, ?_⟩
  · have h : (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.2 + r, G p.1 s) = fun p ↦
        (∫ s in (0 : ℝ)..p.2 + r, G p.1 s) - ∫ s in (0 : ℝ)..p.2, G p.1 s := funext fun p ↦
      (intervalIntegral.integral_interval_sub_left (hii _ _ _) (hii _ _ _)).symm
    refine (continuous_const.mul ?_).add continuous_const
    rw [h]
    exact (hP.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hP
  · intro t y z
    have h : (∫ s in y..y + r, G t s) - ∫ s in z..z + r, G t s =
        (∫ s in z + r..y + r, G t s) - ∫ s in z..y, G t s := by
      rw [intervalIntegral.integral_interval_sub_interval_comm (hii _ _ _) (hii _ _ _) (hii _ _ _),
        intervalIntegral.integral_symm, intervalIntegral.integral_symm (z + r)]
      ring
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr), mul_assoc, h]
    gcongr
    refine (abs_sub _ _).trans ((add_le_add (hbound _ _ _) (hbound _ _ _)).trans_eq ?_)
    rw [add_sub_add_right_eq_sub]
    ring
  · intro t y
    -- the average differs from `G t y` by at most `ε / 2`
    have h : |r⁻¹ * (∫ s in y..y + r, G t s) - G t y| ≤ ε / 2 := by
      have h1 : r⁻¹ * (∫ s in y..y + r, G t s) - G t y =
          r⁻¹ * ∫ s in y..y + r, (G t s - G t y) := by
        rw [intervalIntegral.integral_sub (hii _ _ _) intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp [mul_sub, hr.ne']
      have h2 : |∫ s in y..y + r, (G t s - G t y)| ≤ ε / 2 * r := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s ↦ G t s - G t y)
          (a := y) (b := y + r) (C := ε / 2) fun s hs ↦ by
            rw [uIoc_of_le (by linarith)] at hs
            refine (hclose (a := (t, s)) (b := (t, y)) ?_).le
            rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (by linarith [hs.1]),
              max_eq_right (by linarith [hs.1])]
            linarith [hs.2]
        simpa [Real.norm_eq_abs, abs_of_pos hr] using this
      rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
      linarith
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]

/-- **Peano's theorem** for a scalar field that is continuous, and bounded on `[a, b] × ℝ`: a
solution on `[a, b]` from every start. This one is the limit of strict supersolutions: above each of
its points `(t, φ t)`, some `ψ` with `ψ' ≥ G (t, ψ) + ε` from the same start passes as close as we
like. -/
theorem exists_solution_of_bounded (hG : Continuous (uncurry G)) {L a b : ℝ} (hab : a ≤ b)
    (hL : ∀ t ∈ Icc a b, ∀ y, |G t y| ≤ L) (x₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ∀ y, φ t < y → ∃ ε > 0, ∃ ψ ψ' : ℝ → ℝ, ψ a = x₀ ∧ ψ t < y ∧
        ∀ s ∈ Icc a b, HasDerivWithinAt ψ (ψ' s) (Icc a b) s ∧ G s (ψ s) + ε ≤ ψ' s := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL a ⟨le_rfl, hab⟩ 0)
  -- `G'` is `G` on a box that no approximate solution leaves, extended to be constant outside it
  obtain ⟨R, hR⟩ : ∃ R, R = (L + 2) * (b - a) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact mul_nonneg (by linarith) (by linarith)
  have hbox : x₀ - R ≤ x₀ + R := by linarith
  set G' : ℝ → ℝ → ℝ := fun t y ↦ G (projIcc a b hab t) (projIcc (x₀ - R) (x₀ + R) hbox y)
  have hG' : UniformContinuous (uncurry G') :=
    (CompactSpace.uniformContinuous_of_continuous
      (f := fun p : Icc a b × Icc (x₀ - R) (x₀ + R) ↦ G p.1 p.2)
      (hG.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))).comp
      ((LipschitzWith.projIcc hab).uniformContinuous.prodMap
        (LipschitzWith.projIcc hbox).uniformContinuous)
  have hG'L : ∀ t y, |G' t y| ≤ L := fun t y ↦ hL _ (projIcc a b hab t).property _
  have hG'G : ∀ t ∈ Icc a b, ∀ y, |y - x₀| ≤ R → G' t y = G t y := fun t ht y hy ↦ by
    rw [abs_le] at hy
    simp only [G', projIcc_of_mem hab ht,
      projIcc_of_mem hbox (⟨by linarith, by linarith⟩ : y ∈ Icc (x₀ - R) (x₀ + R))]
  -- Lipschitz approximations `H n`, decreasing to `G'`, and their solutions `ψ n`
  choose H K hH hK hHG using fun n : ℕ ↦
    exists_lipschitz_approx hG' hG'L (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hε1 : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hε0 : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n ↦ by positivity
  have hHL : ∀ n, ∀ t ∈ Icc a b, ∀ y, |H n t y| ≤ L + 2 := fun n t _ y ↦ by
    have := abs_le.mp (hG'L t y)
    rw [abs_le]
    constructor <;> linarith [hHG n t y, hε1 n, hε0 n]
  choose ψ hψ0 hψ using fun n ↦ exists_solution_of_lipschitz (hH n) (hK n) (hHL n) hab x₀
  have hψR : ∀ n, ∀ t ∈ Icc a b, |ψ n t - x₀| ≤ R := fun n t ht ↦ by
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (hψ n)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hHL n s hs _) ⟨le_rfl, hab⟩ ht
    rw [hψ0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - a)]
      at this
    refine this.trans ?_
    rw [hR]
    gcongr
    exact ht.2
  have hanti : ∀ n, ∀ t ∈ Icc a b, ψ (n + 1) t ≤ ψ n t := fun n t ht ↦
    le_of_hasDerivWithinAt_of_lipschitz (hK n) (hψ (n + 1)) (hψ n)
      (fun s _ ↦ by
        have h1 := (hHG (n + 1) s (ψ (n + 1) s)).2
        have h2 := (hHG n s (ψ (n + 1) s)).1
        rw [pow_succ] at h1
        linarith)
      (fun s _ ↦ le_rfl) (by rw [hψ0, hψ0]) ht
  have hlim : ∀ t ∈ Icc a b, Tendsto (fun n ↦ ψ n t) atTop (𝓝 (⨅ n, ψ n t)) := fun t ht ↦
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ hanti n t ht) ⟨x₀ - R, by
      rintro _ ⟨n, rfl⟩
      linarith [(abs_le.mp (hψR n t ht)).1]⟩
  have hd := hasDerivWithinAt_of_tendsto hG'.continuous hH (ε := fun n ↦ 2 * (1 / 2) ^ n)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2)
    (fun n t y ↦ by rw [abs_le]; constructor <;> linarith [hHG n t y, hε0 n]) hHL hψ0 hψ hlim
  refine ⟨fun t ↦ ⨅ n, ψ n t, by simp only [hψ0, ciInf_const], fun t ht ↦ ?_, fun t ht y hy ↦ ?_⟩
  · rw [← hG'G t ht _ (le_of_tendsto ((hlim t ht).sub_const x₀).abs
      (Eventually.of_forall fun n ↦ hψR n t ht))]
    exact hd t ht
  · obtain ⟨n, hn⟩ := ((hlim t ht).eventually (gt_mem_nhds hy)).exists
    refine ⟨(1 / 2) ^ n, hε0 n, ψ n, fun s ↦ H n s (ψ n s), hψ0 n, hn, fun s hs ↦ ⟨hψ n s hs, ?_⟩⟩
    rw [← hG'G s hs _ (hψR n s hs)]
    exact (hHG n s _).1

/-- A function that starts at or below `c`, and does not increase while it is above `c`, stays at or
below `c`. -/
theorem le_const_of_deriv_nonpos {φ φ' : ℝ → ℝ} {a b c : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) (ha : φ a ≤ c)
    (hc : ∀ t ∈ Icc a b, c < φ t → φ' t ≤ 0) {t : ℝ} (ht : t ∈ Icc a b) : φ t ≤ c := by
  by_contra hcon
  have hcont : ContinuousOn (fun s ↦ c - φ s) (Icc a t) := fun s hs ↦
    (continuousWithinAt_const.sub (hφ s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_right ht.2)
  -- after the last time at `c`, `φ` is above `c`, so it does not increase
  obtain ⟨r, hr, hr0, hafter⟩ := exists_last_crossing hcont (by linarith) (by linarith) ht.1
  have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  have hanti : AntitoneOn φ (Icc r t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r t)
      (fun s hs ↦ (hφ s (hsub hs)).continuousWithinAt.mono hsub)
      (fun s hs ↦ (hφ s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact hc s (hsub (Ioo_subset_Icc_self hs)) (by linarith [hafter s ⟨hs.1, hs.2.le⟩])
  linarith [hanti ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2.le]

/-- A function that starts at or above `c`, and does not decrease while it is below `c`, stays at or
above `c`. -/
theorem const_le_of_deriv_nonneg {φ φ' : ℝ → ℝ} {a b c : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) (ha : c ≤ φ a)
    (hc : ∀ t ∈ Icc a b, φ t < c → 0 ≤ φ' t) {t : ℝ} (ht : t ∈ Icc a b) : c ≤ φ t :=
  neg_le_neg_iff.mp (le_const_of_deriv_nonpos (fun t ht ↦ (hφ t ht).fun_neg) (neg_le_neg ha)
    (fun t ht h ↦ neg_nonpos.mpr (hc t ht (neg_lt_neg_iff.mp h))) ht)

/-- If `G ≤ 0` at the level `c`, up to the time `b`, some solution from a start at or below `c`
stays at or below `c`. -/
theorem exists_solution_le_const (hG : Continuous (uncurry G)) {L a b : ℝ} (hab : a ≤ b)
    (hL : ∀ t ∈ Icc a b, ∀ y, |G t y| ≤ L) {x₀ c : ℝ} (hx₀ : x₀ ≤ c)
    (hc : ∀ t ∈ Icc a b, G t c ≤ 0) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, φ t ≤ c := by
  -- solve for the field held constant above `c`
  obtain ⟨φ, hφ0, hφ, -⟩ := exists_solution_of_bounded (G := fun t y ↦ G t (min y c))
    (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, min p.2 c))) hab
    (fun t ht y ↦ hL t ht _) x₀
  have hle : ∀ t ∈ Icc a b, φ t ≤ c := fun t ht ↦
    le_const_of_deriv_nonpos hφ (hφ0.trans_le hx₀)
      (fun s hs h ↦ by rw [min_eq_right h.le]; exact hc s hs) ht
  refine ⟨φ, hφ0, fun t ht ↦ ?_, hle⟩
  simpa only [min_eq_left (hle t ht)] using hφ t ht

/-- If `G ≥ 0` at the level `c`, up to the time `b`, some solution from a start at or above `c`
stays at or above `c`. -/
theorem exists_solution_ge_const (hG : Continuous (uncurry G)) {L a b : ℝ} (hab : a ≤ b)
    (hL : ∀ t ∈ Icc a b, ∀ y, |G t y| ≤ L) {x₀ c : ℝ} (hx₀ : c ≤ x₀)
    (hc : ∀ t ∈ Icc a b, 0 ≤ G t c) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, c ≤ φ t := by
  -- solve for the field held constant below `c`
  obtain ⟨φ, hφ0, hφ, -⟩ := exists_solution_of_bounded (G := fun t y ↦ G t (max y c))
    (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, max p.2 c))) hab
    (fun t ht y ↦ hL t ht _) x₀
  have hge : ∀ t ∈ Icc a b, c ≤ φ t := fun t ht ↦
    const_le_of_deriv_nonneg hφ (hx₀.trans_eq hφ0.symm)
      (fun s hs h ↦ by rw [max_eq_right h.le]; exact hc s hs) ht
  refine ⟨φ, hφ0, fun t ht ↦ ?_, hge⟩
  simpa only [max_eq_left (hge t ht)] using hφ t ht

/-- If `G ≥ 0` at the level `c₁` and `G ≤ 0` at the level `c₂`, some solution from a start between
them stays between them. Here `G` need not be bounded. -/
theorem exists_solution_mem_Icc (hG : Continuous (uncurry G)) {a b : ℝ} (hab : a ≤ b)
    {x₀ c₁ c₂ : ℝ} (hx₀ : x₀ ∈ Icc c₁ c₂) (hc₁ : ∀ t ∈ Icc a b, 0 ≤ G t c₁)
    (hc₂ : ∀ t ∈ Icc a b, G t c₂ ≤ 0) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, φ t ∈ Icc c₁ c₂ := by
  have hc : c₁ ≤ c₂ := hx₀.1.trans hx₀.2
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc c₁ c₂))
    |>.exists_bound_of_continuousOn hG.continuousOn
  -- solve for the field held constant outside `[c₁, c₂]`
  obtain ⟨φ, hφ0, hφ, -⟩ := exists_solution_of_bounded
    (G := fun t y ↦ G t (max c₁ (min y c₂))) (L := L)
    (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, max c₁ (min p.2 c₂)))) hab
    (fun t ht y ↦ hL (t, _) ⟨ht, le_max_left _ _, max_le hc (min_le_right _ _)⟩) x₀
  have hle : ∀ t ∈ Icc a b, φ t ≤ c₂ := fun t ht ↦
    le_const_of_deriv_nonpos hφ (hφ0.trans_le hx₀.2)
      (fun s hs h ↦ by rw [min_eq_right h.le, max_eq_right hc]; exact hc₂ s hs) ht
  have hge : ∀ t ∈ Icc a b, c₁ ≤ φ t := fun t ht ↦
    const_le_of_deriv_nonneg hφ (hx₀.1.trans_eq hφ0.symm)
      (fun s hs h ↦ by
        rw [min_eq_left (h.le.trans hc), max_eq_left h.le]; exact hc₁ s hs) ht
  refine ⟨φ, hφ0, fun t ht ↦ ?_, fun t ht ↦ ⟨hge t ht, hle t ht⟩⟩
  simpa only [min_eq_left (hle t ht), max_eq_right (hge t ht)] using hφ t ht

/-- Separation of variables as an inequality: if `ψ' ≥ k (ψ)` on `[a, b]` with `k` continuous and
positive, then `∫_{ψ a}^{ψ t} dy / k(y) ≥ t - a`. -/
theorem sub_le_integral_inv {k : ℝ → ℝ} (hk : Continuous k) (hkpos : ∀ y, 0 < k y)
    {ψ ψ' : ℝ → ℝ} {a b : ℝ} (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hle : ∀ t ∈ Icc a b, k (ψ t) ≤ ψ' t) {t : ℝ} (ht : t ∈ Icc a b) :
    t - a ≤ ∫ s in ψ a..ψ t, 1 / k s := by
  have hkc : Continuous fun s ↦ 1 / k s := continuous_const.div hk fun s ↦ (hkpos s).ne'
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ (∫ s in ψ a..ψ t, 1 / k s) - t)
      (1 / k (ψ t) * ψ' t - 1) (Icc a b) t := fun t ht ↦
    ((hkc.integral_hasStrictDerivAt (ψ a) (ψ t)).hasDerivAt.comp_hasDerivWithinAt t (hψ t ht)).sub
      (hasDerivWithinAt_id t _)
  have hmono : MonotoneOn (fun t ↦ (∫ s in ψ a..ψ t, 1 / k s) - t) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        rw [sub_nonneg, one_div_mul_eq_div, one_le_div (hkpos _)]
        exact hle t (interior_subset ht)
  have h := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [intervalIntegral.integral_same] at h
  linarith

/-- Let `G ≥ 0`, and `G t y ≥ k y` from the time `s` on, with `1 / k` integrable on `[x₀, x₁]`.
Some solution from `(a, x₀)` rises at least as fast after `s` as separation of variables says: it
is at or above a level `y ≤ x₁` after the time `s + ∫_{x₀}^y du / k(u)`. The function `k` may vanish
on a null set of levels. -/
theorem exists_solution_le_integral_inv (hG : Continuous (uncurry G)) {L a s b : ℝ}
    (hs : s ∈ Icc a b) (hL : ∀ t ∈ Icc a b, ∀ y, |G t y| ≤ L)
    (hG0 : ∀ t ∈ Icc a b, ∀ y, 0 ≤ G t y) {k : ℝ → ℝ} (hk : Continuous k) (hk0 : ∀ y, 0 ≤ k y)
    (hGk : ∀ t ∈ Icc s b, ∀ y, k y ≤ G t y) {x₀ x₁ : ℝ}
    (hint : IntegrableOn (fun y ↦ 1 / k y) (Icc x₀ x₁))
    (hne : ∀ᵐ y, y ∈ Icc x₀ x₁ → k y ≠ 0) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t) ∧
      ∀ t ∈ Icc s b, ∀ y ∈ Icc x₀ x₁, φ t < y → t - s ≤ ∫ u in x₀..y, 1 / k u := by
  obtain ⟨φ, hφ0, hφ, hφψ⟩ := exists_solution_of_bounded hG (hs.1.trans hs.2) hL x₀
  refine ⟨φ, hφ0, hφ, fun t ht y hy hφy ↦ ?_⟩
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  -- a strict supersolution `ψ` that is still below `y` at the time `t`
  obtain ⟨ε, hε, ψ, ψ', hψ0, hψy, hψ⟩ := hφψ t (hsub ht) y hφy
  have hmono : MonotoneOn ψ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun r hr ↦ (hψ r hr).1.continuousWithinAt)
      (fun r hr ↦ (hψ r (interior_subset hr)).1.mono interior_subset)
      fun r hr ↦ by
        linarith [(hψ r (interior_subset hr)).2, hG0 r (interior_subset hr) (ψ r)]
  have hψs : x₀ ≤ ψ s := hψ0 ▸ hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  have hψt : ψ s ≤ ψ t := hmono hs (hsub ht) ht.1
  have hpos : ∀ u, 0 < k u + ε := fun u ↦ by linarith [hk0 u]
  have hkε : Continuous fun u ↦ 1 / (k u + ε) :=
    continuous_const.div (hk.add continuous_const) fun u ↦ (hpos u).ne'
  calc t - s ≤ ∫ u in ψ s..ψ t, 1 / (k u + ε) :=
        sub_le_integral_inv (k := fun u ↦ k u + ε) (hk.add continuous_const) hpos
          (fun r hr ↦ (hψ r (hsub hr)).1.mono hsub)
          (fun r hr ↦ by linarith [(hψ r (hsub hr)).2, hGk r hr (ψ r)]) ht
    _ ≤ ∫ u in x₀..y, 1 / (k u + ε) :=
        intervalIntegral.integral_mono_interval hψs hψt hψy.le
          (Eventually.of_forall fun u ↦ (one_div_pos.mpr (hpos u)).le)
          (hkε.intervalIntegrable _ _)
    _ ≤ ∫ u in x₀..y, 1 / k u := by
        refine intervalIntegral.integral_mono_ae_restrict hy.1 (hkε.intervalIntegrable _ _)
          ((hint.mono_set (by
            rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)).intervalIntegrable) ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne] with u hu huI
        exact one_div_le_one_div_of_le
          (lt_of_le_of_ne (hk0 u) (hu ⟨huI.1, huI.2.trans hy.2⟩).symm) (by linarith)

/-- Two solutions, on `[a, s]` and on `[s, b]`, that agree at `s` join to one on `[a, b]`. -/
theorem exists_solution_join {a s b : ℝ} (hs : s ∈ Icc a b) {u v : ℝ → ℝ} (h : u s = v s)
    (hu : ∀ t ∈ Icc a s, HasDerivWithinAt u (G t (u t)) (Icc a s) t)
    (hv : ∀ t ∈ Icc s b, HasDerivWithinAt v (G t (v t)) (Icc s b) t) :
    ∃ φ : ℝ → ℝ, EqOn φ u (Icc a s) ∧ EqOn φ v (Icc s b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ t, φ t = if t ≤ s then u t else v t := ⟨_, fun _ ↦ rfl⟩
  have hleft : EqOn φ u (Icc a s) := fun t ht ↦ by simp [hφ, ht.2]
  have hright : EqOn φ v (Icc s b) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · simp [hφ, ← h', h]
    · simp [hφ, not_le.mpr h']
  refine ⟨φ, hleft, hright, fun t ht ↦ ?_⟩
  -- the join has the right derivative on each side of `s`
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases h : t ∈ Icc a s
    · rw [hleft h]
      exact (hu t h).congr_of_mem hleft h
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : t ∈ Icc s b
    · rw [hright h]
      exact (hv t h).congr_of_mem hright h
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

/-- Peano's theorem from a point at any time `s` of `[a, b]`: a solution on `[a, b]` through
`(s, x₀)`. Before `s`, it is a solution of the equation reversed in time. -/
theorem exists_solution_through (hG : Continuous (uncurry G)) {L a s b : ℝ} (hs : s ∈ Icc a b)
    (hL : ∀ t ∈ Icc a b, ∀ y, |G t y| ≤ L) (x₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ s = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt φ (G t (φ t)) (Icc a b) t := by
  obtain ⟨u, hu0, hu, -⟩ := exists_solution_of_bounded hG hs.2
    (fun t ht ↦ hL t ⟨hs.1.trans ht.1, ht.2⟩) x₀
  obtain ⟨v, hv0, hv, -⟩ := exists_solution_of_bounded (G := fun t y ↦ -G (-t) y)
    (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (-p.1, p.2))).neg (neg_le_neg hs.1)
    (fun t ht y ↦ by
      rw [abs_neg]; exact hL _ ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩ y) x₀
  have hv' : ∀ t ∈ Icc a s, HasDerivWithinAt (fun t ↦ v (-t)) (G t (v (-t))) (Icc a s) t := by
    intro t ht
    have h := (hv (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩).scomp t
      ((hasDerivAt_neg t).hasDerivWithinAt (s := Icc a s))
      (fun r hr ↦ ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩)
    simpa [Function.comp_def] using h
  obtain ⟨φ, -, hφ, h⟩ := exists_solution_join hs (hv0.trans hu0.symm) hv' hu
  exact ⟨φ, (hφ ⟨le_rfl, hs.2⟩).trans hu0, h⟩

end TimeMonotoneODEs
