import Mlc.Research.PhaseSatelliteComparison
import Mlc.Research.PostCritical
import Mlc.Foundations.FDynRootParabolic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Connected satellite cuts at limit parameters

Strict separation of the target from the cutoff sphere in the pair of
multiplier coordinates allows a cut containing both the target and the
root. For a residual set in the relative closure of the satellite roots,
such cuts exist at arbitrarily small scales, with unbounded periods and
orders. The target can simultaneously have only repelling cycles.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Foundations.Form.PhaseDisk
open scoped Real

namespace MLC.Quadratic.SatelliteLimits

noncomputable section

/-- An actual satellite parameter, with a choice of its local data. -/
structure Root where
  base : MandelbrotSet
  z : ℂ
  n : ℕ
  q : ℕ
  hn : 1 ≤ n
  hq : 2 ≤ q
  hmin : Function.minimalPeriod (fc base) z = n
  hroot : IsPrimitiveRoot (deriv ((fc base)^[n]) z) q
  ζ : ℂ → ℂ
  μ : ℂ → ℂ
  r : ℝ
  R : ℝ
  chart : Satellite base z n q ζ μ r R

theorem Root.norm_one (A : Root) : ‖deriv ((fc A.base)^[A.n]) A.z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one A.hroot.pow_eq_one (by have := A.hq; omega)

private theorem root_with_point {c z : ℂ} {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) :
    ∃ A : Root, (A.base : ℂ) = c ∧ A.n = n ∧ A.q = q ∧ A.z = z := by
  obtain ⟨ζ, μ, r, R, S⟩ := exists_satellite hn hq hmin hroot
  have hc := S.mem_of_new hn hq c (mem_ball_self S.r_pos) (by rw [S.mu_self, norm_one])
  exact ⟨⟨⟨c, hc⟩, z, n, q, hn, hq, hmin, hroot, ζ, μ, r, R, S⟩, rfl, rfl, rfl, rfl⟩

/-- No chart or membership hypothesis is needed to enter the locus. -/
theorem root_of_cycle {c z : ℂ} {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) :
    ∃ A : Root, (A.base : ℂ) = c ∧ A.n = n ∧ A.q = q := by
  obtain ⟨A, ha, hn', hq', _⟩ := root_with_point hn hq hmin hroot
  exact ⟨A, ha, hn', hq'⟩

/-- The old cycle at B is the new cycle at a nearby parameter in A's
chart. The point and multiplier are recorded as well as the period. -/
structure Root.Child (A B : Root) : Prop where
  inside : (B.base : ℂ) ∈ ball (A.base : ℂ) A.r
  ne : B.base ≠ A.base
  period : B.n = A.n * A.q
  point : NewPt A.z (A.n * A.q) A.R A.ζ B.base B.z
  multiplier : A.μ B.base = deriv ((fc B.base)^[B.n]) B.z

/-- The new multiplier is open at the root and takes the value one.
Nearby primitive roots of unity therefore give genuine satellites of
the new cycle, with arbitrarily large rotation order. -/
theorem Root.exists_child_near (A : Root) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Root, dist B.base A.base < ε ∧ A.Child B ∧ k < B.q := by
  let V := ball (A.base : ℂ) (min A.r ε)
  have ho := A.chart.open_new V (ball_subset_ball (min_le_left _ _)) isOpen_ball
  have h1 : (1 : ℂ) ∈ A.μ '' V :=
    ⟨_, mem_ball_self (lt_min A.chart.r_pos hε), A.chart.mu_self⟩
  have ht : Tendsto (fun q : ℕ => Complex.exp (2 * π * Complex.I / q)) atTop (𝓝 1) := by
    have ht' : Tendsto (fun q : ℕ => (2 * π * Complex.I / q : ℂ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp ht'
  obtain ⟨q, ⟨b, hb, he⟩, hq⟩ :=
    ((ht.eventually (ho.mem_nhds h1)).and (eventually_ge_atTop (k + 2))).exists
  have hp : IsPrimitiveRoot (A.μ b) q := by
    rw [he]
    exact Complex.isPrimitiveRoot_exp q (by omega)
  have hne : b ≠ (A.base : ℂ) := fun e => hp.ne_one (by omega) (by rw [e, A.chart.mu_self])
  obtain ⟨hb', hbε⟩ := lt_min_iff.mp (mem_ball.mp hb)
  obtain ⟨y, hy⟩ := A.chart.exists_pt b hb' hne
  have hn : 1 ≤ A.n * A.q := Nat.mul_pos A.hn (by have := A.hq; omega)
  rw [← A.chart.multiplier b hb' hne y hy] at hp
  obtain ⟨B, heB, hnB, hqB, hzB⟩ :=
    root_with_point hn (by omega) (A.chart.period b hb' hne y hy) hp
  refine ⟨B, ?_, ⟨?_, fun e => hne (heB.symm.trans (congrArg Subtype.val e)), hnB, ?_, ?_⟩,
    by omega⟩
  · change dist (B.base : ℂ) A.base < ε
    rwa [heB]
  · rw [heB]
    exact hb'
  · rwa [heB, hzB]
  · rw [heB, hnB, hzB, A.chart.multiplier b hb' hne y hy]

theorem Root.exists_near (A : Root) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Root, dist B.base A.base < ε ∧ B.base ≠ A.base ∧
      B.n = A.n * A.q ∧ k < B.q := by
  obtain ⟨B, hb, h, hq⟩ := A.exists_child_near k hε
  exact ⟨B, hb, h.ne, h.period, hq⟩

/-- Closure in M, including the roots themselves. -/
def locus : Set MandelbrotSet := closure (range Root.base)

/-- Two successive attachments make both the period and the order large. -/
theorem exists_large_near (x : locus) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Root, dist A.base x.val < ε ∧ k < A.n ∧ k < A.q := by
  obtain ⟨_, ⟨A, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp x.property (ε / 2) (half_pos hε)
  obtain ⟨B, hb, _, _, hq⟩ := A.exists_near k (half_pos (half_pos hε))
  obtain ⟨C, hc, _, hn, hq'⟩ := B.exists_near k (half_pos (half_pos hε))
  refine ⟨C, ?_, hn.symm ▸ hq.trans_le (Nat.le_mul_of_pos_left B.q B.hn), hq'⟩
  rw [dist_comm] at ha
  linarith [dist_triangle C.base B.base A.base, dist_triangle C.base A.base x.val]

/-- The target has smaller joint offset than every point of the sphere.
The offset uses the rotation coordinates on M, including at repelling cycles. -/
def Root.Gap (A : Root) (ρ : ℝ) (x : MandelbrotSet) : Prop :=
  dist (x : ℂ) A.base < ρ ∧
    ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → A.chart.offset x < A.chart.offset y

/-- Exact criterion for a separating threshold below a prescribed cap. -/
theorem Root.gap_iff (A : Root) {x : MandelbrotSet} {ρ ε : ℝ} (hr : ρ < A.r) :
    A.Gap ρ x ∧ A.chart.offset x < ε ↔
      ∃ δ ∈ Ioo 0 ε, x ∈ A.chart.cut ρ δ ∧
        ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y := by
  constructor
  · rintro ⟨⟨hx, hs⟩, hε⟩
    have hl := A.norm_one
    obtain ⟨b, hb, h⟩ := A.chart.exists_threshold hl.le hr hs
    obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min hb hε)
    obtain ⟨hdb, hdε⟩ := lt_min_iff.mp hd'
    exact ⟨δ, ⟨lt_of_le_of_lt dist_nonneg hd, hdε⟩, ⟨hx, hd⟩, fun y hy => hdb.trans (h y hy)⟩
  · rintro ⟨δ, hd, hx, hs⟩
    exact ⟨⟨hx.1, fun y hy => hx.2.trans (hs y hy)⟩, hx.2.trans hd.2⟩

/-- Parameters reached by a cut with both radii below ε. -/
def reaches (k : ℕ) (ε : ℝ) : Set MandelbrotSet :=
  {x | ∃ A : Root, k < A.n ∧ k < A.q ∧ ∃ ρ ∈ Ioo 0 ε,
    ρ < A.r ∧ A.Gap ρ x ∧ A.chart.offset x < ε}

theorem isOpen_reaches (k : ℕ) (ε : ℝ) : IsOpen (reaches k ε) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨A, hn, hq, ρ, hρ, hr, hx⟩
  obtain ⟨δ, hd, hc, hs⟩ := (A.gap_iff hr).mp hx
  have ho := (A.chart.cut_of_barrier A.hn A.hq A.hroot hρ.1 hr hd.1 hs).1
  exact mem_of_superset (ho.mem_nhds hc)
    fun _ hy => ⟨A, hn, hq, ρ, hρ, hr, (A.gap_iff hr).mpr ⟨δ, hd, hy, hs⟩⟩

theorem Root.mem_reaches (A : Root) {k : ℕ} (hn : k < A.n) (hq : k < A.q)
    {ε : ℝ} (hε : 0 < ε) : A.base ∈ reaches k ε := by
  obtain ⟨ρ, hρ, hρε, hr, hi⟩ := A.chart.isolating_radii A.hn A.hq A.hmin A.hroot hε
  have hl := A.norm_one
  have hlam : ‖deriv ((fc A.base)^[A.n]) (A.ζ A.base)‖ ≤ 1 := by rw [A.chart.zeta, hl]
  have ht : A.base ∉ limbSet A.base A.z A.n A.ζ A.r := fun h => (not_lt.mpr hlam) h.2.1
  have hzero : A.chart.offset A.base = 0 := by
    rw [Satellite.offset, cycleMap_of_le hlam, A.chart.zeta, Satellite.tau, ite_eq_right ht, dist_self]
  refine ⟨A, hn, hq, ρ, ⟨hρ, hρε⟩, hr, ⟨by simpa using hρ, ?_⟩, hzero.trans_lt hε⟩
  intro y hy
  rw [hzero]
  refine dist_pos.mpr fun e => hρ.ne ?_
  have he := hi y hy.le (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← hy, he, dist_self]

theorem dense_reaches (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Dense (Subtype.val ⁻¹' reaches k ε : Set locus) := by
  refine Metric.dense_iff.mpr fun x b hb => ?_
  obtain ⟨A, ha, hn, hq⟩ := exists_large_near x k hb
  exact ⟨⟨A.base, subset_closure ⟨A, rfl⟩⟩, ha, A.mem_reaches hn hq hε⟩

/-- No bound on the periods of repelling cycles is built into this condition. -/
def AllRepelling (x : MandelbrotSet) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ z : ℂ, (fc x)^[p] z = z → 1 < ‖deriv ((fc x)^[p]) z‖

theorem Root.fixed (A : Root) : (fc A.base)^[A.n] A.z = A.z := by
  rw [← A.hmin, Function.iterate_minimalPeriod]

theorem AllRepelling.ne_root {x : MandelbrotSet} (h : AllRepelling x) (A : Root) :
    x ≠ A.base := by
  rintro rfl
  exact (h A.n A.hn A.z A.fixed).ne A.norm_one.symm

/-- Iterating the old cycle through the rotation order gives multiplier one. -/
theorem Root.parabolic (A : Root) : ParaPt A.base A.z (A.n * A.q) := by
  refine ⟨Nat.mul_pos A.hn (by have := A.hq; omega), ?_, ?_⟩
  · rw [Function.iterate_mul, Function.iterate_fixed A.fixed]
  · have hd := (MLC.Foundations.Form.hasDerivAt_iterate_fc A.base A.z A.n).differentiableAt
    rw [Function.iterate_mul, (HasDerivAt.iterate _ hd.hasDerivAt A.fixed A.q).deriv,
      A.hroot.pow_eq_one]

/-- Below the period of the old cycle all periodic points are repelling. -/
theorem Root.repelling_below (A : Root) {p : ℕ} (hp : 1 ≤ p) (hlt : p < A.n)
    {z : ℂ} (hz : (fc A.base)^[p] z = z) : 1 < ‖deriv ((fc A.base)^[p]) z‖ := by
  refine ParaPt.repelling A.parabolic hp hz ?_
  intro i hi
  have hper : A.z ∈ Function.periodicPts (fc A.base) := Function.mk_mem_periodicPts A.hn A.fixed
  have hm := Function.minimalPeriod_apply_iterate hper i
  rw [hi, A.hmin] at hm
  have he : Function.IsPeriodicPt (fc A.base) p z := hz
  exact hlt.not_ge (hm.symm.trans_le (he.minimalPeriod_le hp))

/-- Strict repulsion for a fixed iterate on a compact test ball is open. -/
theorem isOpen_repelling_on_ball (p m : ℕ) :
    IsOpen {c : ℂ | ∀ z ∈ closedBall (0 : ℂ) (m : ℝ),
      (fc c)^[p] z = z → 1 < ‖deriv ((fc c)^[p]) z‖} := by
  refine isOpen_iff_mem_nhds.mpr fun c hc => ?_
  have hd : Continuous (fun x : ℂ × ℂ => deriv ((fc x.1)^[p]) x.2) := by
    simp_rw [MLC.Foundations.Form.deriv_iterate_fc]
    exact continuous_finsetProd _ fun i _ => continuous_const.mul (continuous_iterate_joint i)
  have hcl : IsClosed {x : ℂ × ℂ | (fc x.1)^[p] x.2 = x.2 ∧
      ‖deriv ((fc x.1)^[p]) x.2‖ ≤ 1} :=
    (isClosed_eq (continuous_iterate_joint p) continuous_snd).inter
      (isClosed_le hd.norm continuous_const)
  change ∀ᶠ b : ℂ in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) (m : ℝ),
    (fc b)^[p] z = z → 1 < ‖deriv ((fc b)^[p]) z‖
  refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
  have hh := hcl.isOpen_compl.mem_nhds (x := (c, z)) (fun h => (hc z hz h.1).not_ge h.2)
  filter_upwards [hh] with x hx he
  exact lt_of_not_ge fun h => hx ⟨he, h⟩

/-- Exhaust the dynamical plane by compact balls. This avoids any
assumption of uniform separation from the unit circle across periods. -/
private theorem repelling_on_ball (p m : ℕ) (hp : 1 ≤ p) :
    ∀ᶠ x : locus in residual locus, ∀ z ∈ closedBall (0 : ℂ) (m : ℝ),
      (fc x.val)^[p] z = z → 1 < ‖deriv ((fc x.val)^[p]) z‖ := by
  let V := {c : ℂ | ∀ z ∈ closedBall (0 : ℂ) (m : ℝ),
    (fc c)^[p] z = z → 1 < ‖deriv ((fc c)^[p]) z‖}
  have ho : IsOpen V := isOpen_repelling_on_ball p m
  change ((fun x : locus => (x.val : ℂ)) ⁻¹' V) ∈ residual locus
  refine residual_of_dense_open (ho.preimage (continuous_subtype_val.comp continuous_subtype_val))
    (Metric.dense_iff.mpr fun x b hb => ?_)
  obtain ⟨A, ha, hn, _⟩ := exists_large_near x p hb
  exact ⟨⟨A.base, subset_closure ⟨A, rfl⟩⟩, ha, fun _ _ hz => A.repelling_below hp hn hz⟩

theorem residual_allRepelling : ∀ᶠ x : locus in residual locus, AllRepelling x.val := by
  refine eventually_countable_forall.mpr fun p => ?_
  by_cases hp : 1 ≤ p
  · have h := eventually_countable_forall.mpr (fun m => repelling_on_ball p m hp)
    filter_upwards [h] with x hx _ z hz
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    exact hx m z (mem_closedBall_zero_iff.mpr hm.le) hz
  · exact Eventually.of_forall fun _ h => (hp h).elim

/-- A test on the target, with no prescribed choice of roots. -/
def RecurrentCuts (x : MandelbrotSet) : Prop :=
  ∀ k : ℕ, x ∈ reaches k (1 / (k + 1 : ℝ))

theorem residual_cuts : ∀ᶠ x : locus in residual locus, RecurrentCuts x.val := by
  refine eventually_countable_forall.mpr fun k => ?_
  exact residual_of_dense_open ((isOpen_reaches k _).preimage continuous_subtype_val)
    (dense_reaches k (by positivity))

theorem dense_limits : Dense {x : locus | RecurrentCuts x.val ∧ AllRepelling x.val} := by
  let _ : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrot
  let _ : CompactSpace locus := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact dense_of_mem_residual (residual_cuts.and residual_allRepelling)

/-- The precise trace at level k comes from a root of period and
rotation order greater than k. The root lies in the piece. -/
def LimitPiece (x : MandelbrotSet) (k : ℕ) (U : Set ℂ) : Prop :=
  ∃ A : Root, k < A.n ∧ k < A.q ∧ (A.base : ℂ) ∈ U ∧
    ∃ ρ δ : ℝ, ρ ∈ Ioo 0 (1 / (k + 1 : ℝ)) ∧ ρ < A.r ∧
      δ ∈ Ioo 0 (1 / (k + 1 : ℝ)) ∧ A.Gap ρ x ∧
      x ∈ A.chart.cut ρ δ ∧
      (∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y) ∧
      Subtype.val ⁻¹' U = A.chart.cut ρ δ ∧
      frontier (Subtype.val ⁻¹' U : Set MandelbrotSet) = A.chart.cutEdge ρ δ

/-- Lift a particular threshold cut to an open plane piece while retaining
its whole relative trace. The target need not be the centre. -/
theorem Root.lift_cut (A : Root) {ρ δ : ℝ} (hρ : 0 < ρ) (hr : ρ < A.r) (hd : 0 < δ)
    (hs : ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y)
    {x : MandelbrotSet} (hx : x ∈ A.chart.cut ρ δ) :
    ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ (A.base : ℂ) ∈ U ∧
      U ⊆ ball (A.base : ℂ) ρ ∧ IsConnected (U ∩ MandelbrotSet) ∧
      Subtype.val ⁻¹' U = A.chart.cut ρ δ ∧
      frontier (Subtype.val ⁻¹' U : Set MandelbrotSet) = A.chart.cutEdge ρ δ := by
  obtain ⟨ho, hp, hc, hf⟩ := A.chart.cut_of_barrier A.hn A.hq A.hroot hρ hr hd hs
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp ho
  let U := V ∩ ball (A.base : ℂ) ρ
  have trace : (Subtype.val ⁻¹' U : Set MandelbrotSet) = A.chart.cut ρ δ := by
    ext y
    have hy : (y : ℂ) ∈ V ↔ y ∈ A.chart.cut ρ δ := Set.ext_iff.mp he y
    exact ⟨fun h => hy.mp h.1, fun h => ⟨hy.mpr h, h.1⟩⟩
  have him : Subtype.val '' A.chart.cut ρ δ = U ∩ MandelbrotSet := by
    rw [← trace, image_preimage_eq_inter_range, Subtype.range_val]
  rw [him] at hc
  refine ⟨U, hv.inter isOpen_ball, show x ∈ Subtype.val ⁻¹' U by rwa [trace], hc.1,
    inter_subset_right, ?_, trace, by rw [trace, hf]⟩
  rw [← him]
  exact (show IsConnected (A.chart.cut ρ δ) from ⟨⟨x, hx⟩, hp⟩).image _
    continuous_subtype_val.continuousOn

/-- Fit a cut into an arbitrary ball about the target. Both the centre
and the target are in the source ball of radius less than half its size. -/
theorem RecurrentCuts.exists_piece {x : MandelbrotSet} (h : RecurrentCuts x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ U ⊆ ball (x : ℂ) ε ∧
      IsConnected (U ∩ MandelbrotSet) ∧ LimitPiece x k U := by
  obtain ⟨m, hm, hmk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (half_pos hε)).and (eventually_ge_atTop k)).exists
  obtain ⟨A, hn, hq, ρ, hρ, hr, hg⟩ := h m
  obtain ⟨δ, hd, hx, hs⟩ := (A.gap_iff hr).mp hg
  obtain ⟨U, hu, hxU, hc, hsub, hcon, trace, hf⟩ := A.lift_cut hρ.1 hr hd.1 hs hx
  have hle : 1 / (m + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  refine ⟨U, hu, hxU, ?_, hcon,
    A, hmk.trans_lt hn, hmk.trans_lt hq, hc, ρ, δ, ⟨hρ.1, hρ.2.trans_le hle⟩, hr,
    ⟨hd.1, hd.2.trans_le hle⟩, hg.1, hx, hs, trace, hf⟩
  intro y hy
  have hy' := mem_ball.mp (hsub hy)
  have hx' := hg.1.1
  rw [dist_comm] at hx'
  exact mem_ball.mpr ((dist_triangle y (A.base : ℂ) x).trans_lt
    ((add_lt_add hy' hx').trans (by linarith [hρ.2.trans hm])))

/-- The comparison at the limit, with the full cut description. The
tower is arbitrary and the regular times need not be return times. -/
theorem RecurrentCuts.comparison_at {x : MandelbrotSet} (h : RecurrentCuts x)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x), D.time = time ∧ ∀ k,
      LimitPiece x k (N.piece k) ∧ D.domain k ⊆ N.piece k ∧
      N.piece k ⊆ ball (x : ℂ) (D.radius k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
      L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨D, N, ht, hs⟩ := comparison_of_pieces (S := MandelbrotSet) (LimitPiece x)
    (fun k _ hb => h.exists_piece k hb) time hne L.width L.width_pos
  refine ⟨D, N, ht, fun k => ?_⟩
  rw [L.modulus_eq]
  exact hs k

/-- Regular times always exist, so the cut condition alone suffices. -/
theorem RecurrentCuts.comparison {x : MandelbrotSet} (hc : RecurrentCuts x) (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
      LimitPiece x k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
        L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨time, _, ht⟩ := exists_regular_times x
  obtain ⟨_, N, _, h⟩ := hc.comparison_at time (fun k => (ht k).2.2) L
  exact ⟨N, fun k => ⟨(h k).1, (h k).2.2.2⟩⟩

/-- A single residual set works for every tower. Its parameters are
different from all the roots supplying the cuts. -/
theorem residual_comparison :
    ∀ᶠ x : locus in residual locus, AllRepelling x.val ∧
      ∀ L : LevelTower, ∃ N : ConnectedNest MandelbrotSet x.val, ∀ k,
        LimitPiece x.val k (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  filter_upwards [residual_allRepelling, residual_cuts] with x hr hc
  exact ⟨hr, hc.comparison⟩

end
end MLC.Quadratic.SatelliteLimits
