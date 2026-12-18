/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Crossing

/-!
# Solutions as limits of Lipschitz approximations

Peano's theorem is not in Mathlib. This file obtains a solution of `y' = G (t, y)`, for a
continuous scalar field `G`, as a limit of solutions of fields `Gₙ` that are Lipschitz in the
level and converge to `G` uniformly:

* `exists_solution_of_lipschitz`: a field that is Lipschitz in the level and bounded has a solution
  (the Picard–Lindelöf theorem of Mathlib);
* `le_of_hasDerivWithinAt_of_lipschitz`: comparison for a field that is Lipschitz in the level;
  a subsolution that starts at or below a supersolution stays at or below it. So monotone
  approximations `Gₙ` give monotone, hence convergent, solutions;
* `hasDerivWithinAt_of_tendsto`: the pointwise limit of the solutions of the `Gₙ` solves
  `y' = G (t, y)`. The `Gₙ` are uniformly bounded, so the solutions are uniformly Lipschitz and the
  limit is continuous; dominated convergence passes to the limit in the integral equation;
* `mul_sub_le_integral_inv`: separation of variables as an inequality. If `ψ' ≥ c k(ψ)` with
  `k > 0`, then `∫ dy / k` along `ψ` grows at least at the rate `c`.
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

/-- Separation of variables as an inequality: if `ψ' ≥ c k(ψ)` on `[a, b]` with `k` continuous and
positive, then `∫_{ψ a}^{ψ t} dy / k(y) ≥ c (t - a)`. -/
theorem mul_sub_le_integral_inv {k : ℝ → ℝ} (hk : Continuous k) (hkpos : ∀ y, 0 < k y)
    {F : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (F t (ψ t)) (Icc a b) t)
    (hF : ∀ t ∈ Ioo a b, c * k (ψ t) ≤ F t (ψ t)) {t : ℝ} (ht : t ∈ Icc a b) :
    c * (t - a) ≤ ∫ s in ψ a..ψ t, 1 / k s := by
  have hkc : Continuous fun s ↦ 1 / k s := continuous_const.div hk fun s ↦ (hkpos s).ne'
  have hH : ∀ y, HasDerivAt (fun y ↦ ∫ s in ψ a..y, 1 / k s) (1 / k y) y := fun y ↦
    (hkc.integral_hasStrictDerivAt (ψ a) y).hasDerivAt
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ (∫ s in ψ a..ψ t, 1 / k s) - c * t)
      (1 / k (ψ t) * F t (ψ t) - c * 1) (Icc a b) t := fun t ht ↦
    ((hH (ψ t)).comp_hasDerivWithinAt t (hψ t ht)).sub ((hasDerivWithinAt_id t _).const_mul c)
  have hmono : MonotoneOn (fun t ↦ (∫ s in ψ a..ψ t, 1 / k s) - c * t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun t ↦ 1 / k (ψ t) * F t (ψ t) - c * 1)
      (fun t ht ↦ (hd t ht).continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [interior_Icc] at ht
      rw [mul_one, sub_nonneg, one_div_mul_eq_div, le_div_iff₀ (hkpos _)]
      exact hF t ht
  have h1 := hmono ⟨le_rfl, hab⟩ ht ht.1
  simp only [intervalIntegral.integral_same] at h1
  linarith

end TimeMonotoneODEs
