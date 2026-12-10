/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Polya
public import TimeMonotoneODEs.SingularLimit.Scaled

/-!
# Arc times

The graph of a path and the completed graph of the barrier are parametrised by the arc coordinate
`r = t + x`, over a horizon `[τ, T₀]`. For a path `φ`, `arcTime τ T₀ φ r` is the first time in
`[τ, T₀]` at which `t + φ t ≥ r`; for the barrier, `barrierArcTime f τ ξ T₀ r` is the last time in
`[τ, T₀]` at which `t + barrier t ≤ r`, and `τ` when there is none. For a continuous
non-decreasing path, and for the barrier, both are non-decreasing and `1`-Lipschitz in `r`.
As `ε → 0`, if the solutions converge pointwise to the barrier, their arc times converge to
those of the barrier, uniformly on compact ranges of `r` by Pólya's lemma
(`tendstoUniformlyOn_arcTime`).
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- The arc time of a path `φ` over the horizon `[τ, T₀]`: the first time at which `t + φ t ≥ r`,
and `T₀` when there is none within the horizon. -/
noncomputable def arcTime (τ T₀ : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sInf (insert T₀ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t})

/-- The arc time of the barrier over `[τ, T₀]`: the last time at which `t + barrier t ≤ r`, and
`τ` when there is none. -/
noncomputable def barrierArcTime (f : ℝ → ℝ → ℝ) (τ ξ T₀ : ℝ) (r : ℝ) : ℝ :=
  sSup (insert τ {t | t ∈ Icc τ T₀ ∧ t + barrier f ξ t ≤ r})

section arcTime

/-! The arc time of a path `φ` which is continuous and non-decreasing on `[τ, T₀]`, with
`φ τ = ξ`: these three facts are all that is used, and the solutions of `ε x' = f (t, x)` within
the bounds have them. -/

variable {T₀ : ℝ} {φ : ℝ → ℝ}

theorem arcTime_bddBelow (hτ : τ ≤ T₀) (r : ℝ) :
    BddBelow (insert T₀ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t}) := by
  refine ⟨τ, ?_⟩
  rintro t (ht | ht)
  · rw [ht]; exact hτ
  · exact ht.1.1

theorem arcTime_mem_Icc (hτ : τ ≤ T₀) (r : ℝ) : arcTime τ T₀ φ r ∈ Icc τ T₀ := by
  refine ⟨le_csInf (insert_nonempty T₀ _) ?_, csInf_le (arcTime_bddBelow hτ r) (mem_insert T₀ _)⟩
  rintro t (ht | ht)
  · rw [ht]; exact hτ
  · exact ht.1.1

/-- When `r ≤ T₀ + φ T₀`, the horizon is itself a candidate, and the set is closed, so the
infimum is a member with `r ≤ t + φ t`. -/
theorem arcTime_mem (hτ : τ ≤ T₀) (hcont : ContinuousOn φ (Icc τ T₀)) {r : ℝ}
    (hr₂ : r ≤ T₀ + φ T₀) : arcTime τ T₀ φ r ∈ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} := by
  have hclosed : IsClosed {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} := by
    have : {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} = Icc τ T₀ ∩ (fun t ↦ t + φ t) ⁻¹' Ici r := by
      ext t; simp [mem_Ici]
    rw [this]
    exact (continuousOn_id.add hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hins : insert T₀ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} = {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} :=
    insert_eq_of_mem ⟨⟨hτ, le_rfl⟩, hr₂⟩
  unfold arcTime; rw [hins]
  exact hclosed.csInf_mem ⟨T₀, ⟨hτ, le_rfl⟩, hr₂⟩ ⟨τ, fun t ht ↦ ht.1.1⟩

/-- Before the arc time, within the horizon, `t + φ t < r`. -/
theorem lt_of_lt_arcTime (hτ : τ ≤ T₀) {r t : ℝ} (hτt : τ ≤ t) (ht : t < arcTime τ T₀ φ r) :
    t + φ t < r := by
  by_contra h
  have htT₀ : t ≤ T₀ := ht.le.trans (arcTime_mem_Icc (φ := φ) hτ r).2
  exact absurd (csInf_le (arcTime_bddBelow hτ r) (mem_insert_of_mem T₀
    (show t ∈ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ t} from ⟨⟨hτt, htT₀⟩, not_lt.mp h⟩))) (not_le.mpr ht)

/-- Beyond the horizon's value `T₀ + φ T₀` the arc time is the horizon. -/
theorem arcTime_eq_horizon (hτ : τ ≤ T₀) (hmono : MonotoneOn φ (Icc τ T₀)) {r : ℝ}
    (hr : T₀ + φ T₀ < r) : arcTime τ T₀ φ r = T₀ := by
  refine le_antisymm (arcTime_mem_Icc hτ r).2 (le_csInf (insert_nonempty T₀ _) ?_)
  rintro t (ht | ht)
  · rw [ht]
  · have := hmono ht.1 ⟨hτ, le_rfl⟩ ht.1.2
    linarith [ht.2, ht.1.2]

/-- At the arc time, `t + φ t = r`, when `τ + ξ ≤ r ≤ T₀ + φ T₀`. -/
theorem arcTime_eq (hτ : τ ≤ T₀) (hcont : ContinuousOn φ (Icc τ T₀)) (hinit : φ τ = ξ) {r : ℝ}
    (hr₁ : τ + ξ ≤ r) (hr₂ : r ≤ T₀ + φ T₀) : arcTime τ T₀ φ r + φ (arcTime τ T₀ φ r) = r := by
  have hmem := arcTime_mem hτ hcont hr₂
  refine le_antisymm ?_ hmem.2
  by_contra hgt
  have hgt' : r < arcTime τ T₀ φ r + φ (arcTime τ T₀ φ r) := not_le.mp hgt
  rcases eq_or_lt_of_le hmem.1.1 with heq | hlt
  · rw [← heq, hinit] at hgt'
    linarith
  · have hcont' : ContinuousWithinAt (fun t ↦ t + φ t) (Icc τ T₀) (arcTime τ T₀ φ r) :=
      continuousWithinAt_id.add (hcont _ hmem.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont'
      (arcTime τ T₀ φ r + φ (arcTime τ T₀ φ r) - r) (by linarith)
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min δ (arcTime τ T₀ φ r - τ) := ⟨_, rfl⟩
    have hdpos : 0 < d := by rw [hd]; exact lt_min hδ (by linarith)
    have hdδ : d ≤ δ := by rw [hd]; exact min_le_left _ _
    have hdτ : d ≤ arcTime τ T₀ φ r - τ := by rw [hd]; exact min_le_right _ _
    set t := arcTime τ T₀ φ r - d / 2 with ht
    have htI : t ∈ Icc τ T₀ := ⟨by linarith, by linarith [hmem.1.2]⟩
    have hdist : dist t (arcTime τ T₀ φ r) < δ := by
      rw [Real.dist_eq, ht, abs_lt]; constructor <;> linarith
    have h := hball htI hdist
    rw [Real.dist_eq, abs_lt] at h
    have hlt' : t < arcTime τ T₀ φ r := by linarith
    have := lt_of_lt_arcTime hτ htI.1 hlt'
    linarith [h.1]

/-- `arcTime` is non-decreasing and `1`-Lipschitz in `r`, since `t + φ t` is non-decreasing with
increments at least those of `t`. -/
theorem arcTime_mono_lipschitz (hτ : τ ≤ T₀) (hcont : ContinuousOn φ (Icc τ T₀))
    (hmono : MonotoneOn φ (Icc τ T₀)) {r r' : ℝ} (hrr : r ≤ r') :
    arcTime τ T₀ φ r ≤ arcTime τ T₀ φ r' ∧ arcTime τ T₀ φ r' ≤ arcTime τ T₀ φ r + (r' - r) := by
  constructor
  · refine le_csInf (insert_nonempty T₀ _) ?_
    rintro t (ht | ht)
    · rw [ht]; exact (arcTime_mem_Icc (φ := φ) hτ r).2
    · exact csInf_le (arcTime_bddBelow hτ r) (mem_insert_of_mem T₀ ⟨ht.1, hrr.trans ht.2⟩)
  · by_cases hcap : r' ≤ T₀ + φ T₀
    · have hm := arcTime_mem hτ hcont (hrr.trans hcap)
      by_cases hc : arcTime τ T₀ φ r + (r' - r) ≤ T₀
      · have hbI : arcTime τ T₀ φ r + (r' - r) ∈ Icc τ T₀ := ⟨by linarith [hm.1.1], hc⟩
        have hφb : φ (arcTime τ T₀ φ r) ≤ φ (arcTime τ T₀ φ r + (r' - r)) :=
          hmono hm.1 hbI (by linarith)
        exact csInf_le (arcTime_bddBelow hτ r') (mem_insert_of_mem T₀ ⟨hbI, by linarith [hm.2]⟩)
      · linarith [(arcTime_mem_Icc (φ := φ) hτ r').2]
    · have h1 := (arcTime_mem_Icc (φ := φ) hτ r').2
      by_cases hr : r ≤ T₀ + φ T₀
      · have hm := arcTime_mem hτ hcont hr
        have := hmono hm.1 ⟨hτ, le_rfl⟩ hm.1.2
        linarith [hm.2, not_le.mp hcap]
      · rw [arcTime_eq_horizon hτ hmono (not_le.mp hr)]
        linarith

/-- The arc time of the graph point `(t, φ t)` is `t`: no earlier time has `u + φ u ≥ t + φ t`. -/
theorem arcTime_add (hτ : τ ≤ T₀) (hcont : ContinuousOn φ (Icc τ T₀))
    (hmono : MonotoneOn φ (Icc τ T₀)) {t : ℝ} (ht : t ∈ Icc τ T₀) :
    arcTime τ T₀ φ (t + φ t) = t := by
  have hr₂ : t + φ t ≤ T₀ + φ T₀ := by
    have := hmono ht ⟨hτ, le_rfl⟩ ht.2
    linarith [ht.2]
  have hm := arcTime_mem hτ hcont hr₂
  refine le_antisymm (csInf_le (arcTime_bddBelow hτ _) (mem_insert_of_mem T₀ ⟨ht, le_rfl⟩)) ?_
  by_contra hlt
  have hlt' : arcTime τ T₀ φ (t + φ t) < t := not_le.mp hlt
  have := hmono hm.1 ht hlt'.le
  linarith [hm.2]

end arcTime

section barrierArcTime

variable {T₀ : ℝ}

theorem barrierArcTime_bddAbove (hτ : τ ≤ T₀) (r : ℝ) :
    BddAbove (insert τ {t | t ∈ Icc τ T₀ ∧ t + barrier f ξ t ≤ r}) := by
  refine ⟨T₀, ?_⟩
  rintro t (ht | ht)
  · rw [ht]; exact hτ
  · exact ht.1.2

theorem barrierArcTime_mem_Icc (hτ : τ ≤ T₀) (r : ℝ) : barrierArcTime f τ ξ T₀ r ∈ Icc τ T₀ := by
  refine ⟨le_csSup (barrierArcTime_bddAbove hτ r) (mem_insert τ _),
    csSup_le (insert_nonempty τ _) ?_⟩
  rintro t (ht | ht)
  · rw [ht]; exact hτ
  · exact ht.1.2

/-- Before the barrier's arc time, `t + barrier t < r`. -/
theorem lt_of_lt_barrierArcTime (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) (hτ : τ ≤ T₀)
    {r t : ℝ} (hτt : τ ≤ t) (ht : t < barrierArcTime f τ ξ T₀ r) : t + barrier f ξ t < r := by
  obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup (insert_nonempty τ _) ht
  rcases ht' with rfl | ht'
  · exact absurd htt' (not_lt.mpr hτt)
  · have := monotoneOn_barrier hf hB hτt (hτt.trans htt'.le) htt'.le
    linarith [ht'.2]

/-- After the barrier's arc time, within the horizon, `t + barrier t > r`. -/
theorem lt_of_barrierArcTime_lt (hτ : τ ≤ T₀) {r t : ℝ} (ht : t ∈ Icc τ T₀)
    (hlt : barrierArcTime f τ ξ T₀ r < t) : r < t + barrier f ξ t := by
  by_contra h
  exact absurd (le_csSup (barrierArcTime_bddAbove hτ r) (mem_insert_of_mem τ ⟨ht, not_lt.mp h⟩))
    (not_le.mpr hlt)

/-- `barrierArcTime` is non-decreasing and `1`-Lipschitz in `r`. -/
theorem barrierArcTime_mono_lipschitz (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) (hτ : τ ≤ T₀)
    {r r' : ℝ} (hrr : r ≤ r') :
    barrierArcTime f τ ξ T₀ r ≤ barrierArcTime f τ ξ T₀ r' ∧
      barrierArcTime f τ ξ T₀ r' ≤ barrierArcTime f τ ξ T₀ r + (r' - r) := by
  constructor
  · exact csSup_le_csSup (barrierArcTime_bddAbove hτ r') (insert_nonempty τ _)
      (insert_subset_insert fun t ht ↦ ⟨ht.1, ht.2.trans hrr⟩)
  · have hτ' := (barrierArcTime_mem_Icc (f := f) (ξ := ξ) hτ r).1
    refine csSup_le (insert_nonempty τ _) ?_
    rintro t (ht | ⟨htI, hle⟩)
    · rw [ht]; linarith
    · by_contra hgt
      have hgt' : barrierArcTime f τ ξ T₀ r + (r' - r) < t := not_le.mp hgt
      have huI : t - (r' - r) ∈ Icc τ T₀ := ⟨by linarith, by linarith [htI.2]⟩
      have h1 := lt_of_barrierArcTime_lt hτ huI (by linarith)
      have h2 := monotoneOn_barrier hf hB huI.1 (huI.1.trans (by linarith : t - (r' - r) ≤ t))
        (by linarith : t - (r' - r) ≤ t)
      linarith

end barrierArcTime

section convergence

variable {T T₀ : ℝ} {φ : ℝ → ℝ → ℝ}

/-- Pointwise convergence of the arc times: `arcTime (φ ε) r → barrierArcTime r` as `ε → 0`, for
every `r`. Before the barrier's arc time `t + φ ε t ≤ t + barrier t < r`, so the solution's arc
time is later; after it `t + barrier t > r`, which the pointwise limit carries to `φ ε` for small
`ε`, so the solution's arc time is earlier. -/
theorem tendsto_arcTime (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε))
    (hlim : ∀ s ∈ Ioo τ T, Tendsto (fun ε ↦ φ ε s) (𝓝[>] 0) (𝓝 (barrier f ξ s)))
    (hT₀ : T₀ ∈ Ioo τ T) (r : ℝ) :
    Tendsto (fun ε ↦ arcTime τ T₀ (φ ε) r) (𝓝[>] 0) (𝓝 (barrierArcTime f τ ξ T₀ r)) := by
  have hτ : τ ≤ T₀ := hT₀.1.le
  have hT₀' : T₀ ∈ Ico τ T := ⟨hT₀.1.le, hT₀.2⟩
  have hsub : Icc τ T₀ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hT₀.2⟩
  have hBI := barrierArcTime_mem_Icc (f := f) (ξ := ξ) hτ r
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨hcont, hmono⟩ := scaled_continuousOn_monotoneOn hf hε (hφ ε hε) (hW ε hε) hT₀'
    rcases lt_or_ge a τ with haτ | haτ
    · exact lt_of_lt_of_le haτ (arcTime_mem_Icc hτ r).1
    · have hlt := lt_of_lt_barrierArcTime hf hB hτ haτ ha
      have haI : a ∈ Icc τ T₀ := ⟨haτ, ha.le.trans hBI.2⟩
      have hbound := (hW ε hε).le_barrier hf hB (hsub haI)
      by_contra hle
      have hle' : arcTime τ T₀ (φ ε) r ≤ a := not_lt.mp hle
      by_cases hr₂ : r ≤ T₀ + φ ε T₀
      · have hmem := arcTime_mem hτ hcont hr₂
        have := hmono hmem.1 haI hle'
        linarith [hmem.2]
      · rw [arcTime_eq_horizon hτ hmono (not_le.mp hr₂)] at hle'
        linarith [hBI.2]
  · rcases le_or_gt b T₀ with hbT | hbT
    · set s := (barrierArcTime f τ ξ T₀ r + b) / 2 with hs
      have hsI : s ∈ Icc τ T₀ := ⟨by linarith [hBI.1], by linarith⟩
      have hsτ : τ < s := by linarith [hBI.1]
      have hsgt : barrierArcTime f τ ξ T₀ r < s := by linarith
      have hr : r < s + barrier f ξ s := lt_of_barrierArcTime_lt hτ hsI hsgt
      have hlim := hlim s ⟨hsτ, lt_of_le_of_lt hsI.2 hT₀.2⟩
      filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : r - s < barrier f ξ s))]
        with ε hε
      have hcand : s ∈ insert T₀ {t | t ∈ Icc τ T₀ ∧ r ≤ t + φ ε t} :=
        mem_insert_of_mem T₀ ⟨hsI, by linarith⟩
      exact lt_of_le_of_lt (csInf_le (arcTime_bddBelow hτ r) hcand) (by linarith)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact lt_of_le_of_lt (arcTime_mem_Icc hτ r).2 hbT

/-- Uniform convergence of the arc times on every compact range of `r`, by Pólya's lemma: the
arc times are non-decreasing in `r`, the limit is continuous. -/
theorem tendstoUniformlyOn_arcTime (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε))
    (hlim : ∀ s ∈ Ioo τ T, Tendsto (fun ε ↦ φ ε s) (𝓝[>] 0) (𝓝 (barrier f ξ s)))
    (hT₀ : T₀ ∈ Ioo τ T) {a b : ℝ} (hab : a ≤ b) :
    TendstoUniformlyOn (fun ε r ↦ arcTime τ T₀ (φ ε) r) (barrierArcTime f τ ξ T₀) (𝓝[>] 0)
      (Icc a b) := by
  have hT₀' : T₀ ∈ Ico τ T := ⟨hT₀.1.le, hT₀.2⟩
  refine tendstoUniformlyOn_Icc_of_monotoneOn hab ?_ ?_
    (fun r _ ↦ tendsto_arcTime hf hB hφ hW hlim hT₀ r)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨hcont, hmono⟩ := scaled_continuousOn_monotoneOn hf hε (hφ ε hε) (hW ε hε) hT₀'
    intro r _ r' _ hrr
    exact (arcTime_mono_lipschitz hT₀.1.le hcont hmono hrr).1
  · refine (LipschitzWith.continuous (K := 1) ?_).continuousOn
    refine LipschitzWith.of_dist_le_mul fun r r' ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total r r' with h | h
    · have := barrierArcTime_mono_lipschitz hf hB hT₀.1.le (f := f) (ξ := ξ) h
      rw [abs_le, abs_of_nonpos (by linarith : r - r' ≤ 0)]; constructor <;> linarith
    · have := barrierArcTime_mono_lipschitz hf hB hT₀.1.le (f := f) (ξ := ξ) h
      rw [abs_le, abs_of_nonneg (by linarith : 0 ≤ r - r')]; constructor <;> linarith

end convergence

end TimeMonotoneODEs
