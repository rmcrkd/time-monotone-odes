module

public import TimeMonotoneODEs.ArcTime
public import TimeMonotoneODEs.Polya

/-!
# The singular limit

For each `ε > 0` let `φ ε` solve `ε x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)` within the bounds,
with the barrier finite. As `ε → 0`:

* `singularLimit_pointwise`: `φ ε t` tends to the barrier at `t`, at every `t ∈ (τ, T)`. Below
  the barrier the field is bounded away from zero on a rectangle reaching back in time, so a
  solution still below the barrier would have climbed out of the rectangle once `ε` is small.
* `singularLimit_hausdorff`: over every horizon `[τ, T₀]` with `T₀ ∈ (τ, T)`, the graph of `φ ε`
  converges in Hausdorff distance to the completed graph of the barrier. In the arc coordinate
  `r = t + x` the arc times of `φ ε` converge pointwise to those of the barrier, uniformly by
  Pólya's lemma, and the parametrisations by arc time put every point of one graph within that
  uniform distance of the other.
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Below the barrier at time `t` the field is bounded away from zero on a rectangle
`[s, t] × [ξ, x]` with `s < t`. -/
theorem exists_pos_lower_bound (hf : TimeMonotone f) {t x : ℝ} (hτt : τ < t) (hξx : ξ ≤ x)
    (hx : x < barrier f ξ t) :
    ∃ s ∈ Ico τ t, ∃ c > 0, ∀ u ∈ Icc s t, ∀ y ∈ Icc ξ x, c ≤ f u y := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < f p.1 p.2} := isOpen_lt continuous_const hf.continuous
  have hsub : ({t} : Set ℝ) ×ˢ Icc ξ x ⊆ {p : ℝ × ℝ | 0 < f p.1 p.2} := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu' : u = t := hu
    have hy' : y ∈ Icc ξ x := hy
    change 0 < f u y
    rw [hu']
    exact pos_of_lt_barrier hy'.1 (lt_of_le_of_lt hy'.2 hx)
  obtain ⟨U, V, hU, _, htU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU t (htU (mem_singleton t))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max τ (t - ρ / 2) := ⟨_, rfl⟩
  have hτs : τ ≤ s := by rw [hs]; exact le_max_left _ _
  have hρs : t - ρ / 2 ≤ s := by rw [hs]; exact le_max_right _ _
  have hst : s < t := by rw [hs]; exact max_lt hτt (by linarith)
  have hrect : Icc s t ×ˢ Icc ξ x ⊆ {p : ℝ × ℝ | 0 < f p.1 p.2} := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu' : u ∈ Icc s t := hu
    have hy' : y ∈ Icc ξ x := hy
    apply hUV
    refine ⟨hball ?_, hKV hy'⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hcomp : IsCompact (Icc s t ×ˢ Icc ξ x) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc s t ×ˢ Icc ξ x).Nonempty := ⟨(t, ξ), ⟨hst.le, le_rfl⟩, ⟨le_rfl, hξx⟩⟩
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hf.continuous.continuousOn
  refine ⟨s, ⟨hτs, hst⟩, Function.uncurry f p, hrect hp, fun u hu y hy ↦ ?_⟩
  exact isMinOn_iff.mp hmin (u, y) ⟨hu, hy⟩

/-- A solution of `ε x' = f (t, x)` within the bounds is non-decreasing. -/
theorem monotoneOn_of_scaled (hf : TimeMonotone f) {T ε : ℝ}
    (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ : IsSolution (fun t x ↦ f t x / ε) τ ξ T ψ)
    (hW : WithinBounds f τ ξ T ψ) : MonotoneOn ψ (Ico τ T) :=
  by
  rcases lt_or_ge τ T with hT | hT
  · have h₀ : 0 ≤ f τ ξ := by
      have h := mul_nonneg (hψ.nonneg_start hT fun t ht ↦ (hW t ht).1) hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at h
    exact hψ.monotoneOn fun _ ht ↦ div_nonneg (nonneg_of_withinBounds hf h₀ hW ht) hε.le
  · rw [Ico_eq_empty (not_lt.mpr hT)]
    exact fun _ h ↦ h.elim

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

section convergence

variable {T T₀ : ℝ} {φ : ℝ → ℝ → ℝ}

/-- A solution of `ε x' = f (t, x)` within the bounds is continuous and non-decreasing on the
horizon `[τ, T₀]`. -/
theorem scaled_continuousOn_monotoneOn (hf : TimeMonotone f) {ε : ℝ}
    (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ : IsSolution (fun t x ↦ f t x / ε) τ ξ T ψ)
    (hW : WithinBounds f τ ξ T ψ) (hT₀ : T₀ ∈ Ico τ T) :
    ContinuousOn ψ (Icc τ T₀) ∧ MonotoneOn ψ (Icc τ T₀) := by
  have hsub : Icc τ T₀ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hT₀.2⟩
  exact ⟨fun t ht ↦ ((hψ.deriv t (hsub ht)).continuousWithinAt).mono hsub,
    (monotoneOn_of_scaled hf hε hψ hW).mono hsub⟩

/-- Pointwise convergence of the arc times: `arcTime (φ ε) r → barrierArcTime r` as `ε → 0`, for
every `r`. Before the barrier's arc time `t + φ ε t ≤ t + barrier t < r`, so the solution's arc
time is later; after it `t + barrier t > r`, which the pointwise limit carries to `φ ε` for small
`ε`, so the solution's arc time is earlier. -/
theorem tendsto_arcTime (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) (hT₀ : T₀ ∈ Ioo τ T) (r : ℝ) :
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
      have hlim := singularLimit_pointwise hf hB hφ hW (t := s) ⟨hsτ, lt_of_le_of_lt hsI.2 hT₀.2⟩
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
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) (hT₀ : T₀ ∈ Ioo τ T) {a b : ℝ} (hab : a ≤ b) :
    TendstoUniformlyOn (fun ε r ↦ arcTime τ T₀ (φ ε) r) (barrierArcTime f τ ξ T₀) (𝓝[>] 0)
      (Icc a b) := by
  have hT₀' : T₀ ∈ Ico τ T := ⟨hT₀.1.le, hT₀.2⟩
  refine tendstoUniformlyOn_Icc_of_monotoneOn hab ?_ ?_
    (fun r _ ↦ tendsto_arcTime hf hB hφ hW hT₀ r)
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

section hausdorff

variable {T T₀ : ℝ} {φ : ℝ → ℝ → ℝ}

/-- The completed graph of the barrier over `[τ, T₀]`: its graph with a vertical segment across
each jump and one at `τ` from `ξ`, traced in the arc coordinate by
`r ↦ (barrierArcTime r, r - barrierArcTime r)` for `r ∈ [τ + ξ, T₀ + barrier T₀]`. -/
noncomputable def completedGraph (f : ℝ → ℝ → ℝ) (τ ξ T₀ : ℝ) : Set (ℝ × ℝ) :=
  (fun r ↦ (barrierArcTime f τ ξ T₀ r, r - barrierArcTime f τ ξ T₀ r)) ''
    Icc (τ + ξ) (T₀ + barrier f ξ T₀)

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
  have hunif := tendstoUniformlyOn_arcTime hf hB hφ hW hT₀ hτξR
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

end hausdorff

end TimeMonotoneODEs
