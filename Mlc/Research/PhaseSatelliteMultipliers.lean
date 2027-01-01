import Mlc.Research.PhaseSatelliteDensity

/-!
# Satellite cuts from multiplier estimates

At a specified parameter, only one of the two rotation coordinates
needs to be estimated. On the attached limb this is the coordinate
of the new cycle. Away from the limb it is the old one. We also give
a sufficient test using both ordinary multipliers and no limb decision.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Foundations.Form.PhaseDisk

namespace MLC.Quadratic.SatelliteLimits

noncomputable section

/-- Error bound for the rotation coordinate of a period p cycle with
multiplier w, relative to a prescribed value u. -/
def cost (p : ℕ) (u w : ℂ) : ℝ := dist w u + 2 * rootRadius p w

theorem cycleMap_lt {p : ℕ} {ζ : ℂ → ℂ} {x : MandelbrotSet} {u : ℂ} {δ : ℝ}
    (hz : (fc x)^[p] (ζ x) = ζ x) (hm : Function.minimalPeriod (fc x) (ζ x) = p)
    (hd : δ ≤ 1) (h : cost p u (deriv ((fc x)^[p]) (ζ x)) < δ) :
    dist (cycleMap ζ p x) u < δ := by
  unfold cost at h
  by_cases hw : ‖deriv ((fc x)^[p]) (ζ x)‖ ≤ 1
  · rw [cycleMap_of_le hw]
    simpa [rootRadius, max_eq_left hw] using h
  have hr : rootRadius p (deriv ((fc x)^[p]) (ζ x)) ≤ 1 := by
    linarith [dist_nonneg (x := deriv ((fc x)^[p]) (ζ x)) (y := u)]
  have hrep := lt_of_not_ge hw
  have he := CycleRoot.norm_sub_le x.property hz hrep (cycleRoot_cycleMap hrep hz hm) hr
  apply lt_of_le_of_lt (dist_triangle _ (deriv ((fc x)^[p]) (ζ x)) _)
  rw [dist_eq_norm]
  linarith

/-- A conservative scalar test. The factor p matters when the periods
vary. This bound also covers multipliers in the closed unit disk. -/
theorem cost_lt {p : ℕ} {u w : ℂ} {δ : ℝ} (hp : 1 ≤ p) (hu : ‖u‖ = 1)
    (hd : δ ∈ Ioc 0 1) (h : 32 * (p : ℝ) * dist w u < δ ^ 2) : cost p u w < δ := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hd' := hd.1
  have hw : dist w u < δ / 2 := by
    nlinarith [hd.2, mul_le_mul_of_nonneg_right hp' (dist_nonneg (x := w) (y := u))]
  have hl : Real.log (max 1 ‖w‖) ≤ dist w u := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_iff_le_add.mpr ?_)
    apply max_le (le_add_of_nonneg_left dist_nonneg)
    rw [dist_eq_norm, ← hu]
    exact sub_le_iff_le_add.mp (norm_sub_norm_le w u)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hr : rootRadius p w < δ / 4 := by
    apply (Real.sqrt_lt' (by positivity : 0 < δ / 4)).mpr
    calc
      _ ≤ 2 * p * dist w u := mul_le_mul (mul_le_of_le_one_right (by positivity) h2)
        hl (Real.log_nonneg (le_max_left _ _)) (by positivity)
      _ < _ := by linarith
  unfold cost
  linarith

def Root.central (A : Root) : ℂ := deriv ((fc A.base)^[A.n]) A.z

def Root.old (A : Root) (x : ℂ) : ℂ := deriv ((fc x)^[A.n]) (A.ζ x)

/-- Only the active coordinate needs a bound. -/
def Root.RawBound (A : Root) (x : MandelbrotSet) (δ : ℝ) : Prop :=
  (x ∉ limbSet A.base A.z A.n A.ζ A.r → cost A.n A.central (A.old x) < δ) ∧
  (x ∈ limbSet A.base A.z A.n A.ζ A.r → cost (A.n * A.q) 1 (A.μ x) < δ)

theorem Root.offset_lt (A : Root) {x : MandelbrotSet} {δ : ℝ}
    (hx : (x : ℂ) ∈ ball (A.base : ℂ) A.r) (hd : δ ∈ Ioc 0 1) (h : A.RawBound x δ) :
    A.chart.offset x < δ := by
  by_cases ht : x ∈ limbSet A.base A.z A.n A.ζ A.r
  · rw [Satellite.offset, ht.2.2, Satellite.tau, ite_eq_left ht, Prod.dist_eq,
      dist_self, max_eq_right dist_nonneg]
    have hne := A.chart.not_mem_self A.norm_one.le ht
    obtain ⟨y, hy⟩ := A.chart.exists_pt x hx hne
    rw [A.chart.newMap_eq (ζ₁ := fun _ => y) hx hne hy]
    refine cycleMap_lt (ζ := fun _ => y) hy.2.1 (A.chart.period x hx hne y hy) hd.2 ?_
    rw [A.chart.multiplier x hx hne y hy]
    exact h.2 ht
  · rw [Satellite.offset, Satellite.tau, ite_eq_right ht, Prod.dist_eq,
      dist_self, max_eq_left dist_nonneg]
    obtain ⟨hz, hm⟩ := A.chart.fixed x hx
    exact cycleMap_lt hz hm hd.2 (h.1 ht)

/-- A choice of chart, source radius and a threshold strictly below
the offset on the cutoff sphere. Independent of the target. -/
structure Window where
  A : Root
  ρ : ℝ
  δ : ℝ
  hρ : 0 < ρ
  hr : ρ < A.r
  hδ : δ ∈ Ioc 0 1
  barrier : ∀ y : MandelbrotSet, dist (y : ℂ) A.base = ρ → δ < A.chart.offset y

theorem Root.exists_window (A : Root) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Window, W.A = A ∧ W.ρ < ε ∧ W.δ < ε := by
  obtain ⟨ρ, hρ, hρε, hr, hi⟩ := A.chart.isolating_radii A.hn A.hq A.hmin A.hroot hε
  have hp (y : MandelbrotSet) (hy : dist (y : ℂ) A.base = ρ) : 0 < A.chart.offset y := by
    refine dist_pos.mpr fun e => hρ.ne ?_
    have he := hi y hy.le (congrArg Prod.fst e) (congrArg Prod.snd e)
    rw [← hy, he, dist_self]
  obtain ⟨b, hb, h⟩ := A.chart.exists_threshold A.norm_one.le hr hp
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min hb (lt_min hε one_pos))
  obtain ⟨hdb, hde, hd1⟩ := (lt_min_iff.trans (and_congr_right fun _ => lt_min_iff)).mp hd'
  exact ⟨⟨A, ρ, δ, hρ, hr, ⟨hd, hd1.le⟩, fun y hy => hdb.trans (h y hy)⟩, rfl, hρε, hde⟩

namespace Window

def Fits (W : Window) (x : MandelbrotSet) : Prop :=
  dist (x : ℂ) W.A.base < W.ρ ∧ W.A.RawBound x W.δ

/-- This stronger test uses neither rotation coordinate at x. -/
def Close (W : Window) (x : MandelbrotSet) : Prop :=
  dist (x : ℂ) W.A.base < W.ρ ∧
    32 * (W.A.n : ℝ) * dist (W.A.old x) W.A.central < W.δ ^ 2 ∧
    32 * ((W.A.n * W.A.q : ℕ) : ℝ) * dist (W.A.μ x) 1 < W.δ ^ 2

theorem Close.fits {W : Window} {x : MandelbrotSet} (h : W.Close x) : W.Fits x :=
  ⟨h.1, fun _ => cost_lt W.A.hn W.A.norm_one W.hδ h.2.1,
    fun _ => cost_lt (Nat.mul_pos W.A.hn (by have := W.A.hq; omega)) norm_one W.hδ h.2.2⟩

theorem Fits.mem_cut {W : Window} {x : MandelbrotSet} (h : W.Fits x) :
    x ∈ W.A.chart.cut W.ρ W.δ :=
  ⟨h.1, W.A.offset_lt (mem_ball.mpr (h.1.trans W.hr)) W.hδ h.2⟩

theorem Fits.gap {W : Window} {x : MandelbrotSet} (h : W.Fits x) : W.A.Gap W.ρ x :=
  ⟨h.1, fun y hy => h.mem_cut.2.trans (W.barrier y hy)⟩

theorem eventually_close (W : Window) : ∀ᶠ x in 𝓝 W.A.base, W.Close x := by
  have ho : ContinuousAt (fun x : MandelbrotSet => W.A.old x) W.A.base :=
    ContinuousAt.comp (g := W.A.old) (analyticAt_multiplier W.A.n
      (W.A.chart.analytic _ (mem_ball_self W.A.chart.r_pos))).continuousAt
      continuous_subtype_val.continuousAt
  have hm : ContinuousAt (fun x : MandelbrotSet => W.A.μ x) W.A.base :=
    ContinuousAt.comp (g := W.A.μ) (W.A.chart.mu_analytic _
      (mem_ball_self W.A.chart.r_pos)).continuousAt continuous_subtype_val.continuousAt
  have he : W.A.old W.A.base = W.A.central := by unfold Root.old; rw [W.A.chart.zeta]; rfl
  have hp := sq_pos_of_pos W.hδ.1
  unfold Close
  refine Filter.Eventually.and (ball_mem_nhds W.A.base W.hρ) (Filter.Eventually.and ?_ ?_)
  · exact ((ho.dist continuousAt_const).const_mul _).eventually_lt continuousAt_const
      (by simpa [he] using hp)
  · exact ((hm.dist continuousAt_const).const_mul _).eventually_lt continuousAt_const
      (by simpa [W.A.chart.mu_self] using hp)

/-- Record the source window and its exact relative trace. -/
def Piece (W : Window) (U : Set ℂ) : Prop :=
  (W.A.base : ℂ) ∈ U ∧ U ⊆ ball (W.A.base : ℂ) W.ρ ∧
    Subtype.val ⁻¹' U = W.A.chart.cut W.ρ W.δ ∧
    frontier (Subtype.val ⁻¹' U : Set MandelbrotSet) = W.A.chart.cutEdge W.ρ W.δ

/-- The successful indices may be sparse. No growth assumption on
n or q is required, and each piece comes from the supplied sequence. -/
theorem comparison_at {x : MandelbrotSet} (W : ℕ → Window)
    (hr : Tendsto (fun i => (W i).ρ) atTop (𝓝 0)) (h : ∃ᶠ i in atTop, (W i).Fits x)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x), D.time = time ∧ ∀ k,
      (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball (x : ℂ) (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  let Q (k : ℕ) (U : Set ℂ) := ∃ i ≥ k, (W i).Fits x ∧ (W i).Piece U
  have hp (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ U ⊆ ball (x : ℂ) ε ∧
        IsConnected (U ∩ MandelbrotSet) ∧ Q k U := by
    obtain ⟨i, hi, hik, hρ⟩ := (h.and_eventually ((eventually_ge_atTop k).and
      (hr.eventually_lt_const (half_pos hε)))).exists
    obtain ⟨U, hu, hx, hc, hs, hcon, ht, hf⟩ := (W i).A.lift_cut (W i).hρ
      (W i).hr (W i).hδ.1 (W i).barrier hi.mem_cut
    refine ⟨U, hu, hx, ?_, hcon, i, hik, hi, hc, hs, ht, hf⟩
    intro y hy
    have hd := hi.1
    rw [dist_comm] at hd
    exact mem_ball.mpr ((dist_triangle y ((W i).A.base : ℂ) x).trans_lt
      ((add_lt_add (mem_ball.mp (hs hy)) hd).trans (by linarith)))
  obtain ⟨D, N, ht, hs⟩ := comparison_of_pieces (S := MandelbrotSet) Q hp time hne
    L.width L.width_pos
  refine ⟨D, N, ht, fun k => ?_⟩
  rw [L.modulus_eq]
  exact hs k

/-- In particular, frequent simultaneous scalar bounds suffice. -/
theorem comparison {x : MandelbrotSet} (W : ℕ → Window)
    (hr : Tendsto (fun i => (W i).ρ) atTop (𝓝 0)) (h : ∃ᶠ i in atTop, (W i).Close x)
    (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
      (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨time, _, ht⟩ := exists_regular_times x
  obtain ⟨_, N, _, hs⟩ := comparison_at W hr (h.mono fun _ hi => hi.fits)
    time (fun k => (ht k).2.2) L
  exact ⟨N, fun k => ⟨(hs k).1, (hs k).2.2.2⟩⟩

end Window

/-- A sequence of actual child cycles. The two scalar estimates hold
at a common target. Each next closed source ball in M is entirely
inside the preceding set of good parameters. -/
structure ChildChain (W : ℕ → Window) (x : MandelbrotSet) : Prop where
  child : ∀ k, (W k).A.Child (W (k+1)).A
  nested : ∀ k, ∀ y ∈ closedBall (W (k+1)).A.base (W (k+1)).ρ, (W k).Close y
  size : ∀ k, (W k).ρ < 1 / (k + 1 : ℝ) ∧ (W k).δ < 1 / (k + 1 : ℝ)
  large : ∀ k, k < (W k).A.n ∧ k < (W k).A.q
  close : ∀ k, (W k).Close x

namespace ChildChain

variable {W : ℕ → Window} {x : MandelbrotSet}

theorem radii (h : ChildChain W x) : Tendsto (fun k => (W k).ρ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (W k).hρ.le) (fun k => (h.size k).1.le)

theorem tendsto (h : ChildChain W x) : Tendsto (fun k => (W k).A.base) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.radii.eventually_lt_const hε] with k hk
  rw [dist_comm]
  exact (h.close k).1.trans hk

theorem recurrent (h : ChildChain W x) : RecurrentCuts x := by
  intro k
  have hf := (h.close k).fits
  exact ⟨(W k).A, (h.large k).1, (h.large k).2, (W k).ρ, ⟨(W k).hρ, (h.size k).1⟩,
    (W k).hr, hf.gap, hf.mem_cut.2.trans (h.size k).2⟩

/-- The cuts in the comparison come from the very same chain. -/
theorem comparison (h : ChildChain W x) (L : LevelTower) :
    ∃ N : ConnectedNest MandelbrotSet x, ∀ k,
      (∃ i ≥ k, (W i).Fits x ∧ (W i).Piece (N.piece k)) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) :=
  Window.comparison W h.radii (Eventually.of_forall h.close).frequently L

end ChildChain

private def Repels (p : ℕ) (x : MandelbrotSet) : Prop :=
  1 ≤ p → ∀ z : ℂ, (fc x)^[p] z = z → 1 < ‖deriv ((fc x)^[p]) z‖

private theorem repels_near (A : Root) {p : ℕ} (hlt : p < A.n) :
    ∀ᶠ x in 𝓝 A.base, Repels p x := by
  by_cases hp : 1 ≤ p
  · have h := (isOpen_repelling_on_ball p 3).mem_nhds (x := (A.base : ℂ))
      (fun _ _ hz => A.repelling_below hp hlt hz)
    filter_upwards [(continuous_subtype_val.tendsto A.base).eventually h] with x hx _ z hz
    have hb := mem_closedBall_zero_iff.mp (mandelbrot_subset_closedBall x.property)
    apply hx z _ hz
    rw [mem_closedBall_zero_iff]
    norm_num
    exact CriticalReturn.periodic_bound (by linarith : ‖(x : ℂ)‖ ≤ 3) hp hz
  · exact Eventually.of_forall fun _ h => (hp h).elim

/-- A single step protects the multiplier tests at the parent and
strict repulsion for the current iterate throughout the next ball. -/
private def Step (k b : ℕ) (W V : Window) : Prop :=
  W.A.Child V.A ∧ k + 1 < V.A.q ∧ b < V.A.q ∧
    (V.ρ < 1 / ((k + 1 : ℕ) + 1 : ℝ) ∧ V.δ < 1 / ((k + 1 : ℕ) + 1 : ℝ)) ∧
    ∀ y ∈ closedBall V.A.base V.ρ, W.Close y ∧ Repels k y

private theorem next_window (k b : ℕ) (W : {W : Window // k < W.A.n})
    {η : ℝ} (hη : 0 < η) :
    ∃ V : {V : Window // k + 1 < V.A.n}, Step k b W.val V.val ∧
      dist W.val.A.base V.val.A.base + V.val.ρ < η := by
  obtain ⟨d, hd, hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (W.val.eventually_close.and (repels_near W.val.A W.property))
  have hmin := half_pos (lt_min hd hη)
  obtain ⟨B, hb, hc, hq⟩ := W.val.A.exists_child_near (max (k+1) b) hmin
  have hn : W.val.A.n < B.n := by
    rw [hc.period]
    exact lt_mul_of_one_lt_right W.val.A.hn W.val.A.hq
  obtain ⟨V, he, hv, ht⟩ := B.exists_window
    (lt_min hmin (by positivity : 0 < 1 / ((k + 1 : ℕ) + 1 : ℝ)))
  subst B
  have hsum : dist W.val.A.base V.A.base + V.ρ < min d η := by
    rw [dist_comm]
    exact (add_lt_add hb (lt_min_iff.mp hv).1).trans_le (by linarith)
  refine ⟨⟨V, Nat.lt_of_le_of_lt W.property hn⟩, ?_, (lt_min_iff.mp hsum).2⟩
  refine ⟨hc, (max_lt_iff.mp hq).1, (max_lt_iff.mp hq).2,
    ⟨(lt_min_iff.mp hv).2, (lt_min_iff.mp ht).2⟩, ?_⟩
  intro y hy
  apply hs y
  rw [dist_comm, add_comm] at hsum
  exact mem_ball.mpr ((dist_triangle y V.A.base W.val.A.base).trans_lt
    ((add_le_add_left (mem_closedBall.mp hy) _).trans_lt (lt_min_iff.mp hsum).1))

/-- Impose any positive cap determined by the current window on the
next displacement plus the next source radius. -/
theorem Root.exists_chain_with (A : Root) (b : ℕ → ℕ) (η : Window → ℝ)
    (hη : ∀ V, 0 < η V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (x : MandelbrotSet), (W 0).A = A ∧ dist x A.base < ε ∧
      (∀ k, b k < (W (k+1)).A.q) ∧ ChildChain W x ∧ AllRepelling x ∧
      ∀ k, dist (W k).A.base (W (k+1)).A.base + (W (k+1)).ρ < η (W k) := by
  obtain ⟨V, he, hv, ht⟩ := A.exists_window (lt_min hε one_pos)
  choose next hnext using fun k w => next_window k (b k) w (hη w.val)
  let s : ∀ k : ℕ, {W : Window // k < W.A.n} :=
    Nat.rec (motive := fun k => {W : Window // k < W.A.n}) ⟨V, V.A.hn⟩ next
  let W := fun k => (s k).val
  have step (k : ℕ) : Step k (b k) (W k) (W (k+1)) := (hnext k (s k)).1
  let K := fun k => closedBall (W k).A.base (W k).ρ
  have hsub (k : ℕ) : K (k+1) ⊆ K k := by
    intro y hy
    exact mem_closedBall.mpr ((step k).2.2.2.2 y hy).1.1.le
  let _ : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrot
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hsub (fun k => ⟨_, mem_closedBall_self (W k).hρ.le⟩)
    isClosed_closedBall.isCompact (fun _ => isClosed_closedBall)
  have hx' (k : ℕ) := (step k).2.2.2.2 x (mem_iInter.mp hx (k+1))
  refine ⟨W, x, he, ?_, fun k => (step k).2.2.1,
    ⟨fun k => (step k).1, fun k y hy => ((step k).2.2.2.2 y hy).1, ?_, ?_,
      fun k => (hx' k).1⟩, fun p => (hx' p).2, fun k => (hnext k (s k)).2⟩
  · rw [← he]
    exact (hx' 0).1.1.trans (lt_min_iff.mp hv).1
  · rintro (_ | k)
    · simpa [show W 0 = V from rfl] using And.intro (lt_min_iff.mp hv).2 (lt_min_iff.mp ht).2
    · exact (step k).2.2.2.1
  · intro k
    refine ⟨(s k).property, ?_⟩
    cases k with
    | zero => have := V.A.hq; change 0 < V.A.q; omega
    | succ k => exact (step k).2.1

/-- Starting at any satellite root, choose successive rotation orders
above arbitrary prescribed bounds. A common limit passes every scalar
test and all of its periodic points are repelling. The roots are chosen
during the construction, with no assertion about prescribed itineraries. -/
theorem Root.exists_chain (A : Root) (b : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : ℕ → Window) (x : MandelbrotSet), (W 0).A = A ∧ dist x A.base < ε ∧
      (∀ k, b k < (W (k+1)).A.q) ∧ ChildChain W x ∧ AllRepelling x := by
  obtain ⟨W, x, hw, hx, hb, hc, hr, _⟩ :=
    A.exists_chain_with b Window.ρ Window.hρ hε
  exact ⟨W, x, hw, hx, hb, hc, hr⟩

/-- Even with prescribed lower bounds on successive orders, these
all-repelling limits are dense in the whole Mandelbrot boundary. -/
theorem closure_chain_limits (b : ℕ → ℕ) :
    closure (Subtype.val '' {x : MandelbrotSet | AllRepelling x ∧ ∃ W : ℕ → Window,
      ChildChain W x ∧ ∀ k, b k < (W (k+1)).A.q}) = frontier MandelbrotSet := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_frontier) ?_
  · rintro _ ⟨x, ⟨_, W, h, _⟩, rfl⟩
    exact h.recurrent.mem_frontier
  · rw [← closure_roots_eq_frontier]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨A, rfl⟩
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨W, x, _, hx, hb, hc, hr⟩ := A.exists_chain b hε
    exact ⟨_, ⟨x, ⟨hr, W, hc, hb⟩, rfl⟩, by rw [dist_comm]; exact hx⟩

end
end MLC.Quadratic.SatelliteLimits
