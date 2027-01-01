import Mlc.Research.PhaseSatelliteDistance
import Mlc.Research.RealSlice

/-!
# Rotation coordinates on overlapping satellite charts

A child's old cycle is the parent's new cycle throughout the common
parameter disk. It suffices for some iterate of the chosen point to
stay in the local neighbourhood used to specify the new cycle.
-/

open Set Metric Topology Filter MLC.Quadratic

namespace MLC.Quadratic.SatelliteLimits

noncomputable section

namespace Root

def overlap (A B : Root) : Set ℂ :=
  ball (A.base : ℂ) A.r ∩ ball (B.base : ℂ) B.r

abbrev limb (A : Root) : Set MandelbrotSet := limbSet A.base A.z A.n A.ζ A.r

variable {A B : Root}

theorem isOpen_overlap (A B : Root) : IsOpen (A.overlap B) :=
  isOpen_ball.inter isOpen_ball

theorem preconnected_overlap (A B : Root) : IsPreconnected (A.overlap B) :=
  ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

namespace Child

theorem base_mem (h : A.Child B) : (B.base : ℂ) ∈ A.overlap B :=
  ⟨h.inside, mem_ball_self B.chart.r_pos⟩

/-- The strict spatial conditions persist. Periodicity comes from
the child's chart, including when we change its marked point. -/
private theorem new_near (h : A.Child B) {c : ℂ} (hc : c ∈ A.overlap B) (i : ℕ)
    (hy : NewPt A.z (A.n * A.q) A.R A.ζ c ((fc c)^[i] (B.ζ c))) :
    ∀ᶠ d in 𝓝 c, NewPt A.z (A.n * A.q) A.R A.ζ d ((fc d)^[i] (B.ζ d)) := by
  have ht : ContinuousAt (fun d => (fc d)^[i] (B.ζ d)) c :=
    (continuous_iterate_joint i).continuousAt.comp
      (continuousAt_id.prodMk (B.chart.analytic c hc.2).continuousAt)
  have hs := (ht.sub continuousAt_const).norm.eventually_lt continuousAt_const hy.1
  have hn := (ht.sub (A.chart.analytic c hc.1).continuousAt).eventually_ne
    (sub_ne_zero.mpr hy.2.2)
  filter_upwards [hs, hn, isOpen_ball.mem_nhds hc.2] with d hd hn' hb
  have hp : Function.IsPeriodicPt (fc d) B.n (B.ζ d) := (B.chart.fixed d hb).1
  exact ⟨hd, by rw [← h.period]; exact (hp.apply_iterate i).eq, sub_ne_zero.mp hn'⟩

theorem eventually_new (h : A.Child B) :
    ∀ᶠ c in 𝓝 (B.base : ℂ), NewPt A.z (A.n * A.q) A.R A.ζ c (B.ζ c) :=
  h.new_near h.base_mem 0 (by simpa only [Function.iterate_zero_apply, B.chart.zeta] using h.point)

/-- The ordinary multipliers agree on the entire intersection by
analytic continuation from the child centre. -/
theorem multiplier_eq (h : A.Child B) : EqOn A.μ B.old (A.overlap B) := by
  have ha : AnalyticOnNhd ℂ A.μ (A.overlap B) := fun c hc => A.chart.mu_analytic c hc.1
  have hb : AnalyticOnNhd ℂ B.old (A.overlap B) :=
    fun c hc => analyticAt_multiplier B.n (B.chart.analytic c hc.2)
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb (A.preconnected_overlap B) h.base_mem ?_
  have hne : (B.base : ℂ) ≠ A.base := fun e => h.ne (Subtype.ext e)
  filter_upwards [h.eventually_new, isOpen_ball.mem_nhds h.inside,
    isOpen_ne.mem_nhds hne] with c hy hc hn
  unfold old
  rw [h.period, A.chart.multiplier c hc hn _ hy]

/-- The parent centre cannot lie in the child's chart. Its parabolic
orbit has smaller exact period than the child's old orbit. -/
theorem ne_parent (h : A.Child B) {c : ℂ} (hc : c ∈ A.overlap B) : c ≠ A.base := by
  rintro rfl
  have hb := B.chart.fixed A.base hc.2
  have hr : 1 < ‖B.old A.base‖ := by
    refine ParaPt.repelling A.parabolic B.hn hb.1 ?_
    intro i hi
    have hp : A.z ∈ Function.periodicPts (fc A.base) :=
      Function.mk_mem_periodicPts A.hn A.fixed
    have he := Function.minimalPeriod_apply_iterate hp i
    rw [hi, hb.2, A.hmin, h.period] at he
    exact (lt_mul_of_one_lt_right A.hn A.hq).ne he.symm
  rw [← h.multiplier_eq hc, A.chart.mu_self] at hr
  simp at hr

private def Hits (A B : Root) (c : ℂ) : Prop :=
  ∃ i : ℕ, NewPt A.z (A.n * A.q) A.R A.ζ c ((fc c)^[i] (B.ζ c))

/-- If no iterate is a new point, one local continuation of a new
point avoids all B.n iterates. This finite separation persists. -/
private theorem misses_near (h : A.Child B) {c : ℂ} (hc : c ∈ A.overlap B)
    (hm : ¬ Hits A B c) : ∀ᶠ d in 𝓝 c, ¬ Hits A B d := by
  obtain ⟨y, hy⟩ := A.chart.exists_pt c hc.1 (h.ne_parent hc)
  obtain ⟨γ, he, ht, hg⟩ := A.chart.continuation c hc.1 (h.ne_parent hc) y hy
  have hall : ∀ᶠ d in 𝓝 c, ∀ j : Fin B.n, (fc d)^[j.val] (B.ζ d) ≠ γ d := by
    refine eventually_all.mpr fun j => ?_
    have hd : ContinuousAt (fun d => (fc d)^[j.val] (B.ζ d)) c :=
      (continuous_iterate_joint j.val).continuousAt.comp
        (continuousAt_id.prodMk (B.chart.analytic c hc.2).continuousAt)
    have hne : (fc c)^[j.val] (B.ζ c) ≠ γ c := fun hj =>
      hm ⟨j.val, by rw [hj, he]; exact hy⟩
    filter_upwards [(hd.sub ht).eventually_ne (sub_ne_zero.mpr hne)] with d hd'
    exact sub_ne_zero.mp hd'
  filter_upwards [hall, hg, (A.isOpen_overlap B).mem_nhds hc] with d hd hγ hd'
  rintro ⟨i, hi⟩
  obtain ⟨j, hj⟩ := A.chart.orbit d hd'.1 (h.ne_parent hd') _ hi _ hγ
  have hp : Function.IsPeriodicPt (fc d) B.n (B.ζ d) := (B.chart.fixed d hd'.2).1
  apply hd ⟨(j+i) % B.n, Nat.mod_lt _ B.hn⟩
  exact (hp.iterate_mod_apply (j+i)).trans ((Function.iterate_add_apply _ _ _ _).trans hj)

/-- At least one representative of the child's old orbit belongs to
the parent's new cycle throughout the common disk. -/
theorem exists_new_iterate (h : A.Child B) {c : ℂ} (hc : c ∈ A.overlap B) :
    ∃ i : ℕ, NewPt A.z (A.n * A.q) A.R A.ζ c ((fc c)^[i] (B.ζ c)) := by
  let U := A.overlap B ∩ {d | Hits A B d}
  let V := A.overlap B ∩ {d | ¬ Hits A B d}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro d ⟨hd, i, hi⟩
    filter_upwards [(A.isOpen_overlap B).mem_nhds hd, h.new_near hd i hi] with w hw hi'
    exact ⟨hw, i, hi'⟩
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro d ⟨hd, hn⟩
    filter_upwards [(A.isOpen_overlap B).mem_nhds hd, h.misses_near hd hn] with w hw hn'
    exact ⟨hw, hn'⟩
  have hs : A.overlap B ⊆ U ∪ V := fun d hd =>
    (em (Hits A B d)).imp (fun hh => ⟨hd, hh⟩) (fun hh => ⟨hd, hh⟩)
  by_contra hm
  obtain ⟨_, _, ⟨_, hit⟩, _, miss⟩ := A.preconnected_overlap B U V hu hv hs
    ⟨_, h.base_mem, h.base_mem, 0, h.eventually_new.self_of_nhds⟩ ⟨c, hc, hc, hm⟩
  exact miss hit

/-- The rotation coordinates agree on M throughout the overlap. The
repelling case uses invariance of the ray portrait along an orbit. -/
theorem newMap_eq (h : A.Child B) {x : MandelbrotSet} (hx : (x : ℂ) ∈ A.overlap B) :
    newMap A.z (A.n * A.q) A.R A.ζ A.μ x = cycleMap B.ζ B.n x := by
  have he : A.μ x = deriv ((fc x)^[B.n]) (B.ζ x) := h.multiplier_eq hx
  by_cases hm : ‖A.μ x‖ ≤ 1
  · have hb : ‖deriv ((fc x)^[B.n]) (B.ζ x)‖ ≤ 1 := by rwa [← he]
    rw [newMap, ite_eq_left hm, cycleMap_of_le hb]
    exact he
  have hr : 1 < ‖deriv ((fc x)^[B.n]) (B.ζ x)‖ := by
    rw [← he]
    exact lt_of_not_ge hm
  obtain ⟨hz, hp⟩ := B.chart.fixed x hx.2
  obtain ⟨i, hi⟩ := h.exists_new_iterate hx
  let γ : ℂ → ℂ := fun c => (fc c)^[i] (B.ζ c)
  have hy : NewPt A.z (A.n * A.q) A.R A.ζ x (γ x) := hi
  have hne := h.ne_parent hx
  rw [A.chart.newMap_eq (ζ₁ := γ) hx.1 hne hy]
  have hg : 1 < ‖deriv ((fc x)^[A.n * A.q]) (γ x)‖ := by
    rw [A.chart.multiplier x hx.1 hne _ hy]
    exact lt_of_not_ge hm
  refine CycleRoot.unique x.property hy.2.1 hg
    (cycleRoot_cycleMap hg hy.2.1 (A.chart.period x hx.1 hne _ hy)) ?_
  have ho := CycleRoot.iterate x.property hz hr (cycleRoot_cycleMap hr hz hp) i
  rw [← h.period]
  exact ho

variable {x : MandelbrotSet}

/-- On the parent limb, the offset on the intersection is exactly
the distance from the child's old rotation coordinate to one. -/
theorem offset_eq (h : A.Child B) (ha : x ∈ A.limb)
    (hb : (x : ℂ) ∈ ball (B.base : ℂ) B.r) :
    A.chart.offset x = dist (cycleMap B.ζ B.n x) 1 := by
  rw [Satellite.offset, ha.2.2, Satellite.tau, ite_eq_left ha, h.newMap_eq ⟨ha.1, hb⟩,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg]

/-- Both limb hypotheses supply the required chart memberships. -/
theorem offset_on_limbs (h : A.Child B) (ha : x ∈ A.limb) (hb : x ∈ B.limb) :
    A.chart.offset x = dist B.central 1 := by
  rw [h.offset_eq ha hb.1, hb.2.2]
  rfl

theorem cut_on_limbs (h : A.Child B) (ha : x ∈ A.limb) (hb : x ∈ B.limb)
    (ρ δ : ℝ) :
    x ∈ A.chart.cut ρ δ ↔ dist (x : ℂ) A.base < ρ ∧ dist B.central 1 < δ := by
  change dist (x : ℂ) A.base < ρ ∧ A.chart.offset x < δ ↔ _
  rw [h.offset_on_limbs ha hb]

theorem offset_lower (h : A.Child B) (ha : x ∈ A.limb) (hb : x ∈ B.limb) :
    1 ≤ (B.q : ℝ) * A.chart.offset x := by
  rw [h.offset_on_limbs ha hb]
  exact primitive_dist_lower B.hroot B.hq

theorem offset_of_two (h : A.Child B) (ha : x ∈ A.limb) (hb : x ∈ B.limb) (hq : B.q = 2) :
    A.chart.offset x = 2 := by
  have hp : IsPrimitiveRoot B.central 2 := by rw [← hq]; exact B.hroot
  rw [h.offset_on_limbs ha hb, hp.eq_neg_one_of_two_right, dist_eq_norm,
    show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_ofNat]

/-- On a connected subset of the overlap in M the parent limb flag
cannot change. In particular a child centre can be used as a witness. -/
theorem limb_iff (h : A.Child B) {U : Set MandelbrotSet} (hu : IsPreconnected U)
    (hs : ∀ y ∈ U, (y : ℂ) ∈ A.overlap B) {y : MandelbrotSet} (hx : x ∈ U) (hy : y ∈ U) :
    x ∈ A.limb ↔ y ∈ A.limb := by
  let V := {z : MandelbrotSet | (z : ℂ) ∈ A.overlap B ∧ z ∉ A.limb}
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have hz' : (z : ℂ) ∈ A.overlap B := hz.1
    exact Filter.Eventually.and
      ((continuous_subtype_val.tendsto z).eventually ((A.isOpen_overlap B).mem_nhds hz'))
      (A.chart.eventually_not_mem hz'.1 (h.ne_parent hz') hz.2)
  have hc : U ⊆ A.limb ∪ V := fun z hz =>
    (em (z ∈ A.limb)).imp id (fun hh => ⟨hs z hz, hh⟩)
  have ht : U ⊆ A.limb ∨ U ⊆ V :=
    isPreconnected_iff_subset_of_disjoint.mp hu A.limb V (A.chart.isOpen_limbSet) hv hc
      (eq_empty_of_forall_notMem fun _ ⟨_, hi, ho⟩ => ho.2 hi)
  rcases ht with ht | ht
  · exact iff_of_true (ht hx) (ht hy)
  · exact iff_of_false (ht hx).2 (ht hy).2

end Child
private theorem cycle_dist_le_two {p : ℕ} {ζ : ℂ → ℂ} {x : MandelbrotSet} {u : ℂ}
    (hz : (fc x)^[p] (ζ x) = ζ x) (hp : Function.minimalPeriod (fc x) (ζ x) = p)
    (hu : ‖u‖ = 1) : dist (cycleMap ζ p x) u ≤ 2 := by
  have hl : ‖cycleMap ζ p x‖ ≤ 1 := by
    by_cases h : ‖deriv ((fc x)^[p]) (ζ x)‖ ≤ 1
    · rwa [cycleMap_of_le h]
    have hr := lt_of_not_ge h
    obtain ⟨m, hm, he⟩ := CycleRoot.pow_eq_one x.property hz hr (cycleRoot_cycleMap hr hz hp)
    exact (Complex.norm_eq_one_of_pow_eq_one he (by omega)).le
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith)

theorem offset_le_two (A : Root) {x : MandelbrotSet}
    (hx : (x : ℂ) ∈ ball (A.base : ℂ) A.r) : A.chart.offset x ≤ 2 := by
  by_cases ht : x ∈ A.limb
  · have hne := A.chart.not_mem_self A.norm_one.le ht
    obtain ⟨y, hy⟩ := A.chart.exists_pt x hx hne
    rw [Satellite.offset, ht.2.2, Satellite.tau, ite_eq_left ht,
      A.chart.newMap_eq (ζ₁ := fun _ => y) hx hne hy, Prod.dist_eq,
      dist_self, max_eq_right dist_nonneg]
    exact cycle_dist_le_two (ζ := fun _ => y) hy.2.1 (A.chart.period x hx hne y hy) (by simp)
  · rw [Satellite.offset, Satellite.tau, ite_eq_right ht, Prod.dist_eq,
      dist_self, max_eq_left dist_nonneg]
    exact cycle_dist_le_two (A.chart.fixed x hx).1 (A.chart.fixed x hx).2 A.norm_one

/-- At maximal offset, a gap is possible only when the sphere test
is vacuous. Connectedness then puts all of M inside the ball. -/
theorem gap_iff_of_two (A : Root) {x : MandelbrotSet} (hx : A.chart.offset x = 2)
    {ρ : ℝ} (hr : ρ < A.r) :
    A.Gap ρ x ↔ MandelbrotSet ⊆ ball (A.base : ℂ) ρ := by
  constructor
  · intro h z hz
    by_contra hn
    have hle := le_of_not_gt (mt mem_ball.mpr hn)
    have hρ : 0 < ρ := dist_nonneg.trans_lt h.1
    obtain ⟨w, hw, he⟩ := isConnected_mandelbrot_set.isPreconnected.intermediate_value
      A.base.property hz (continuous_id.dist (continuous_const (y := (A.base : ℂ)))).continuousOn
      ⟨by simpa using hρ.le, hle⟩
    have he' : dist w (A.base : ℂ) = ρ := he
    exact (h.2 ⟨w, hw⟩ he').not_ge ((A.offset_le_two (x := ⟨w, hw⟩)
      (mem_ball.mpr (he'.trans_lt hr))).trans_eq hx.symm)
  · intro hs
    exact ⟨mem_ball.mp (hs x.property), fun y hy => ((mem_ball.mp (hs y.property)).ne hy).elim⟩

/-- Any admissible threshold cut containing a maximal-offset target
is the whole relative space, even without a cap on the threshold. -/
theorem cut_eq_univ_of_two (A : Root) {x : MandelbrotSet} (hx : A.chart.offset x = 2)
    {ρ δ : ℝ} (hr : ρ < A.r)
    (hs : ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y)
    (hc : x ∈ A.chart.cut ρ δ) : A.chart.cut ρ δ = univ := by
  have hg : A.Gap ρ x := ⟨hc.1, fun y hy => hc.2.trans (hs y hy)⟩
  have hall := (A.gap_iff_of_two hx hr).mp hg
  apply eq_univ_of_forall
  intro y
  have hy := mem_ball.mp (hall y.property)
  have hδ : 2 < δ := hx.symm.trans_lt hc.2
  exact ⟨hy, (A.offset_le_two (x := y) (mem_ball.mpr (hy.trans hr))).trans_lt hδ⟩

/-- The real parameters −2 and 0 in M cannot both lie in an open
ball of radius at most one. -/
theorem not_gap_of_two (A : Root) {x : MandelbrotSet} (hx : A.chart.offset x = 2)
    {ρ : ℝ} (hr : ρ < A.r) (hρ : ρ ≤ 1) : ¬ A.Gap ρ x := by
  intro hg
  have hall := (A.gap_iff_of_two hx hr).mp hg
  have h0 : (0 : ℂ) ∈ MandelbrotSet := by
    simpa using mem_mandelbrot_of_real (x := 0) (by norm_num) (by norm_num)
  have h2 : (-2 : ℂ) ∈ MandelbrotSet := by
    simpa using mem_mandelbrot_of_real (x := -2) le_rfl (by norm_num)
  have hd := dist_triangle (-2 : ℂ) (A.base : ℂ) 0
  rw [dist_zero_right, norm_neg, Complex.norm_ofNat, dist_comm (A.base : ℂ) 0] at hd
  linarith [mem_ball.mp (hall h0), mem_ball.mp (hall h2)]

/-! ## Locating nearby children in the parent limb -/

/-- When the new cycle attracts, the old cycle repels. -/
private theorem old_repels (A : Root) {c : ℂ} (hc : c ∈ ball (A.base : ℂ) A.r)
    (hm : ‖A.μ c‖ < 1) : 1 < ‖A.old c‖ := by
  have hn : c ≠ (A.base : ℂ) := by
    rintro rfl
    simp [A.chart.mu_self] at hm
  obtain ⟨y, hy⟩ := A.chart.exists_pt c hc hn
  have hp : 1 ≤ A.n * A.q := Nat.mul_pos A.hn (by have := A.hq; omega)
  have hb := inBasin_of_attracting hy.2.1
    (by rw [A.chart.multiplier c hc hn y hy]; exact hm)
  refine repelling_of_inBasin hp hb A.hn (A.chart.fixed c hc).1 ?_
  intro i hi
  have he := Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hp hy.2.1) i
  rw [hi, (A.chart.fixed c hc).2, A.chart.period c hc hn y hy] at he
  exact (lt_mul_of_one_lt_right A.hn A.hq).ne he

/-- A disk about one avoided by the new multiplier on the cutoff sphere. -/
private theorem new_barrier (A : Root) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < A.r) :
    ∃ δ > 0, ∀ c ∈ sphere (A.base : ℂ) ρ, δ < dist (A.μ c) 1 := by
  have hb {c : ℂ} (hc : c ∈ sphere (A.base : ℂ) ρ) : c ∈ ball (A.base : ℂ) A.r :=
    (mem_sphere.mp hc).trans_lt hr
  have hf : ContinuousOn (fun c => dist (A.μ c) 1) (sphere (A.base : ℂ) ρ) :=
    fun c hc => ((A.chart.mu_analytic c (hb hc)).continuousAt.continuousWithinAt.dist
      continuousWithinAt_const)
  by_cases he : (sphere (A.base : ℂ) ρ).Nonempty
  · obtain ⟨c, hc, hm⟩ := (isCompact_sphere _ _).exists_isMinOn he hf
    have hn : c ≠ (A.base : ℂ) := dist_pos.mp (hρ.trans_eq (mem_sphere.mp hc).symm)
    obtain ⟨δ, hd, hl⟩ := exists_between (dist_pos.mpr (A.chart.mu_ne c (hb hc) hn))
    exact ⟨δ, hd, fun _ hy => hl.trans_le (hm hy)⟩
  · exact ⟨1, one_pos, fun c hc => (he ⟨c, hc⟩).elim⟩

private theorem cap_closure {J P : Set ℂ} (hj : IsClosed J) (ho : IsOpen P)
    {δ : ℝ} (hd : 0 < δ) {w : ℂ} (hx : w ∈ P) (hm : ‖w‖ ≤ 1) (hδ : dist w 1 < δ)
    (he : ∀ z ∈ ball (1 : ℂ) δ ∩ ball 0 1, z ∈ P ↔ z ∈ J) : (1 : ℂ) ∈ J := by
  let V := ball (1 : ℂ) δ ∩ ball 0 1
  have hv : IsPreconnected V := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hcov : V ⊆ P ∪ Jᶜ := fun z hz =>
    (em (z ∈ J)).imp (he z hz).mpr id
  have hsub : V ∩ (P ∩ Jᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨hz, hp, hn⟩ => hn ((he z hz).mp hp)
  have h1 : (1 : ℂ) ∈ closure V := isOpen_ball.inter_closure
    ⟨mem_ball_self hd, by rw [closure_ball _ one_ne_zero]; simp⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hv _ _ ho hj.isOpen_compl hcov hsub with h | h
  · exact closure_minimal (fun z hz => (he z hz).mp (h hz)) hj h1
  · have hxcl : w ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hm
    obtain ⟨z, hz, hz'⟩ := _root_.mem_closure_iff.mp hxcl _ (isOpen_ball.inter ho) ⟨hδ, hx⟩
    exact (h ⟨hz.1, hz'⟩ ((he z ⟨hz.1, hz'⟩).mp hz.2)).elim

/-- In a sufficiently small cap at one, fixing the old rotation value
and projecting by the new multiplier gives a relatively open and closed
subset of the open unit cap. A repelling old cycle over its rim suffices
to make this image nonempty. -/
private theorem limb_of_cap (A : Root) {ρ δ : ℝ} (hr : ρ < A.r) (hd : 0 < δ)
    (hs : ∀ c ∈ sphere (A.base : ℂ) ρ, δ < dist (A.μ c) 1)
    {x : MandelbrotSet} (hx : dist (x : ℂ) A.base < ρ) (hrx : 1 < ‖A.old x‖)
    (hm : ‖A.μ x‖ ≤ 1) (hδ : dist (A.μ x) 1 < δ) : x ∈ A.limb := by
  let _ : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrot
  let K := closedBall A.base ρ
  let σ := cycleMap A.ζ A.n
  let D := {y ∈ K | σ y = σ x}
  let J := (fun y : MandelbrotSet => A.μ y) '' D
  let V := ball (1 : ℂ) δ ∩ ball 0 1
  have hk {y : MandelbrotSet} (hy : y ∈ K) : (y : ℂ) ∈ ball (A.base : ℂ) A.r :=
    (mem_closedBall.mp hy).trans_lt hr
  have hd' : IsClosed D := isClosed_closedBall.isClosed_eq
    (fun y hy => (A.chart.continuousAt_sigma (hk hy)).continuousWithinAt) continuousOn_const
  have hm' : ContinuousOn (fun y : MandelbrotSet => A.μ y) D := by
    intro y hy
    exact (ContinuousAt.comp (g := A.μ) (A.chart.mu_analytic y (hk hy.1)).continuousAt
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hj : IsClosed J := (hd'.isCompact.image_of_continuousOn hm').isClosed
  let O := {c : ℂ | c ∈ ball (A.base : ℂ) ρ ∧
    ∀ᶠ d in 𝓝 c, ∀ h : d ∈ MandelbrotSet, σ ⟨d, h⟩ = σ x}
  have ho : IsOpen (A.μ '' O) := A.chart.open_new O
    (fun _ h => ball_subset_ball hr.le h.1) (isOpen_ball.inter isOpen_setOfPred_eventually_nhds)
  have hmem (y : MandelbrotSet) (hy : dist (y : ℂ) A.base < ρ) (he : σ y = σ x)
      (hp : 1 < ‖A.old y‖) : (y : ℂ) ∈ O := by
    obtain ⟨e, he', hv⟩ := Metric.eventually_nhds_iff_ball.mp
      (A.chart.sigma_eventually_eq (mem_ball.mpr (hy.trans hr)) hp)
    refine ⟨hy, ?_⟩
    filter_upwards [ball_mem_nhds (y : ℂ) he'] with d hd h
    exact (hv ⟨d, h⟩ hd).trans he
  have hxO : A.μ x ∈ A.μ '' O := ⟨_, hmem x hx rfl hrx, rfl⟩
  have hOJ (w : ℂ) (hw : w ∈ V) (hO : w ∈ A.μ '' O) : w ∈ J := by
    obtain ⟨c, hc, rfl⟩ := hO
    have hcM := A.chart.mem_of_new A.hn A.hq c (ball_subset_ball hr.le hc.1)
      (mem_ball_zero_iff.mp hw.2).le
    exact ⟨⟨c, hcM⟩, ⟨(mem_ball.mp hc.1).le, hc.2.self_of_nhds hcM⟩, rfl⟩
  have hJO (w : ℂ) (hw : w ∈ V) (hj' : w ∈ J) : w ∈ A.μ '' O := by
    obtain ⟨y, hy, rfl⟩ := hj'
    have hy' : dist (y : ℂ) A.base < ρ := lt_of_le_of_ne (mem_closedBall.mp hy.1)
      (fun e => (hs y (mem_sphere.mpr e)).not_ge (mem_ball.mp hw.1).le)
    exact ⟨_, hmem y hy' hy.2 (A.old_repels (hk hy.1) (mem_ball_zero_iff.mp hw.2)), rfl⟩
  obtain ⟨y, hy, he⟩ := cap_closure hj ho hd hxO hm hδ
    (fun w hw => ⟨hOJ w hw, hJO w hw⟩)
  have he' : y = A.base := Subtype.ext (Classical.byContradiction fun hn => A.chart.mu_ne y (hk hy.1) hn he)
  have hl : ‖deriv ((fc A.base)^[A.n]) (A.ζ A.base)‖ ≤ 1 := by rw [A.chart.zeta, A.norm_one]
  refine ⟨hx.trans hr, hrx, hy.2.symm.trans ?_⟩
  rw [he']
  exact (cycleMap_of_le hl).trans (by rw [A.chart.zeta])

/-- Sufficiently close children of a fixed chart are on its limb.
The neighbourhood depends on the parent, independently of the child. -/
theorem children_in_limb (A : Root) :
    ∃ ε > 0, ∀ B : Root, A.Child B → dist B.base A.base < ε → B.base ∈ A.limb := by
  obtain ⟨ρ, hp, hr⟩ := exists_between A.chart.r_pos
  obtain ⟨δ, hd, hs⟩ := A.new_barrier hp hr
  have hμ := (A.chart.mu_analytic A.base (mem_ball_self A.chart.r_pos)).continuousAt
  obtain ⟨ε, he, hu⟩ := Metric.continuousAt_iff.mp hμ δ hd
  refine ⟨min ρ ε, lt_min hp he, fun B h hb => ?_⟩
  have hlt : A.n < B.n := by
    rw [h.period]
    exact lt_mul_of_one_lt_right A.hn A.hq
  have hf := A.chart.fixed B.base h.inside
  refine A.limb_of_cap hr hd hs (lt_min_iff.mp hb).1
    (B.repelling_below A.hn hlt hf.1) ?_ ?_
  · rw [h.multiplier, B.norm_one]
  · simpa only [A.chart.mu_self] using hu (x := (B.base : ℂ)) (lt_min_iff.mp hb).2

/-- Arbitrarily near a root there are actual children on its limb,
with no supplied limb membership. -/
theorem exists_child_on_limb (A : Root) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Root, dist B.base A.base < ε ∧ A.Child B ∧ k < B.q ∧ B.base ∈ A.limb := by
  obtain ⟨d, hd, hl⟩ := A.children_in_limb
  obtain ⟨B, hb, hc, hq⟩ := A.exists_child_near k (lt_min hε hd)
  exact ⟨B, (lt_min_iff.mp hb).1, hc, hq, hl B hc (lt_min_iff.mp hb).2⟩

/-- The two limb hypotheses have simultaneous witnesses, with an
arbitrarily large child order. No particular order is prescribed. -/
theorem exists_common_limb (A : Root) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B C : Root, A.Child B ∧ B.Child C ∧ k < B.q ∧ k < C.q ∧
      dist C.base A.base < ε ∧ C.base ∈ A.limb ∧ C.base ∈ B.limb := by
  obtain ⟨B, hb, hc, hq, hl⟩ := A.exists_child_on_limb k (half_pos hε)
  obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp (A.chart.isOpen_limbSet) B.base hl
  obtain ⟨C, hj, hh, ho, hm⟩ := B.exists_child_on_limb k (lt_min hd (half_pos hε))
  refine ⟨B, C, hc, hh, hq, ho, ?_, hs (mem_ball.mpr (lt_min_iff.mp hj).1), hm⟩
  exact (dist_triangle C.base B.base A.base).trans_lt
    ((add_lt_add (lt_min_iff.mp hj).2 hb).trans_le (by linarith))

/-- Sufficiently close child cuts lie entirely on the parent's limb.
The smallness assumption concerns the next centre and radius together,
so the connected child cut stays in the overlap. -/
theorem children_cuts_in_limb (A : Root) :
    ∃ ε > 0, ∀ W : Window, A.Child W.A → dist A.base W.A.base + W.ρ < ε →
      W.A.chart.cut W.ρ W.δ ⊆ A.limb := by
  obtain ⟨d, hd, hmem⟩ := A.children_in_limb
  refine ⟨min d A.r, lt_min hd A.chart.r_pos, fun W hc hs x hx => ?_⟩
  obtain ⟨hd', hr⟩ := lt_min_iff.mp hs
  have hl : W.A.base ∈ A.limb := hmem W.A hc (by rw [dist_comm]; linarith [W.hρ])
  obtain ⟨_, hp, _, _⟩ := W.A.chart.cut_of_barrier W.A.hn W.A.hq W.A.hroot
    W.hρ W.hr W.hδ.1 W.barrier
  have hb := W.eventually_close.self_of_nhds.fits.mem_cut
  refine (hc.limb_iff hp ?_ hx hb).mpr hl
  intro y hy
  refine ⟨?_, hy.1.trans W.hr⟩
  rw [dist_comm, add_comm] at hr
  exact mem_ball.mpr ((dist_triangle (y : ℂ) (W.A.base : ℂ) A.base).trans_lt
    ((add_lt_add_left hy.1 _).trans hr))

/-- On both limbs a bounded next order precludes all sufficiently
small thresholds, independently of the source radii or displacements. -/
theorem eventually_miss_of_bounded_orders {W : ℕ → Root} {x : MandelbrotSet}
    {ρ δ : ℕ → ℝ} {b : ℕ} (hd : Tendsto δ atTop (𝓝 0))
    (hc : ∀ᶠ k in atTop, (W k).Child (W (k+1)) ∧ x ∈ (W k).limb ∧
      x ∈ (W (k+1)).limb ∧ (W (k+1)).q ≤ b) :
    ∀ᶠ k in atTop, x ∉ (W k).chart.cut (ρ k) (δ k) := by
  filter_upwards [hc, hd.eventually_lt_const (by positivity : 0 < 1 / (b + 1 : ℝ))]
    with k hk hδ hx
  have hoff : (W k).chart.offset x < δ k := hx.2
  have hl := hk.1.offset_lower hk.2.1 hk.2.2.1
  have hq : ((W (k+1)).q : ℝ) ≤ b + 1 := by
    exact_mod_cast hk.2.2.2.trans (Nat.le_succ b)
  have hn : 0 ≤ (W k).chart.offset x := dist_nonneg
  exact hl.not_gt ((mul_le_mul_of_nonneg_right hq hn).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (hoff.trans hδ)))

/-- One all-repelling parameter lies on every attached limb of a
chain chosen from any initial root. Every offset has the exact child
formula, and the orders can exceed arbitrary prescribed bounds. -/
theorem exists_chain_on_limbs (A : Root) (b : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (x : MandelbrotSet), (W 0).A = A ∧ dist x A.base < ε ∧
      (∀ k, b k < (W (k+1)).A.q) ∧ ChildChain W x ∧ AllRepelling x ∧
      ∀ k, x ∈ (W k).A.limb ∧ (W k).A.chart.offset x = dist (W (k+1)).A.central 1 := by
  choose d hd hm using fun V : Window => V.A.children_cuts_in_limb
  obtain ⟨W, x, ha, hx, hq, h, hr, hs⟩ := A.exists_chain_with b d hd hε
  have hl (k : ℕ) : x ∈ (W k).A.limb :=
    hm (W k) (W (k+1)) (h.child k) (hs k) (h.close (k+1)).fits.mem_cut
  exact ⟨W, x, ha, hx, hq, h, hr,
    fun k => ⟨hl k, (h.child k).offset_on_limbs (hl k) (hl (k+1))⟩⟩

end Root

end
end MLC.Quadratic.SatelliteLimits
