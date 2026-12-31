import Mlc.Foundations.FFormPhaseDisk
import Mlc.Foundations.FQcOpenAnnulusComparison

/-!
# Parameter pieces cut out by the moving critical orbit

Use a certified disk of univalence to pull back a round phase disk.
The next closed piece need only land inside the smaller disk. This leaves
a proper one-sheeted subannulus inside the actual parameter annulus.
-/

namespace MLC.Foundations.Form.PhaseDisk

open Set Metric MeasureTheory MLC.Research
open scoped ENNReal

noncomputable section

variable {c : ℂ} {r a b : ℝ} {n : ℕ}

/-- Restrict the parameter to a disk and its critical image to W. -/
def pullback (c : ℂ) (n : ℕ) (r : ℝ) (W : Set ℂ) : Set ℂ :=
  ball c r ∩ phase n ⁻¹' W

/-- Properness and a uniform fibre bound on every open restriction of the branch. -/
theorem proper_pullback (hr : 0 < r) (h : error c r n < ‖slope c n‖)
    {W : Set ℂ} (ho : IsOpen W)
    (hw : W ⊆ ball (phase n c) ((‖slope c n‖ - error c r n) * r)) :
    ProperHolomorphic (phase n) (pullback c n r W) W ∧
      SurjOn (phase n) (pullback c n r W) W ∧
      ∀ w : ℂ, {t ∈ pullback c n r W | phase n t = w}.encard ≤ (1 : ℕ) := by
  have hi : InjOn (phase n) (ball c r) := (injOn_phase h).mono ball_subset_closedBall
  have hsub := hw.trans (ball_subset_image hr h)
  refine ⟨⟨isOpen_ball.inter (ho.preimage (differentiable_phase n).continuous), ho,
    fun _ hz => hz.2, (differentiable_phase n).differentiableOn, ?_⟩, ?_,
    Qc.fibre_bound_one (hi.mono inter_subset_left)⟩
  · intro C hC hc
    obtain ⟨_, g, hg, hn, hgf, hfg⟩ := Riem.exists_holomorphic_inverse isOpen_ball
      (differentiable_phase n).differentiableOn hi
    have heq : pullback c n r W ∩ phase n ⁻¹' C = ball c r ∩ phase n ⁻¹' C :=
      Subset.antisymm (fun _ hz => ⟨hz.1.1, hz.2⟩) (fun _ hz => ⟨⟨hz.1, hC hz.2⟩, hz.2⟩)
    rw [heq]
    exact Qc.isCompact_preimage_of_inverse hg.continuousOn hn hgf hfg C (hC.trans hsub) hc
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hsub hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- A round phase disk pulled back along the branch at c. -/
def piece (c : ℂ) (n : ℕ) (r b : ℝ) := pullback c n r (ball (phase n c) b)

/-- Compare a phase annulus with the entire parameter ring. The marked inner
set E can be strictly smaller than the pullback of the inner closed disk. -/
theorem round_le_piece (hr : 0 < r) (h : error c r n < ‖slope c n‖)
    (ha : 0 < a) (hab : a < b) (hb : b < (‖slope c n‖ - error c r n) * r)
    {E : Set ℂ} (he : E ⊆ pullback c n r (closedBall (phase n c) a)) :
    ENNReal.ofReal (Real.log (b / a) / (2 * Real.pi)) ≤
      extWidth volume (loopFamily (piece c n r b \ E) E (piece c n r b)) := by
  have hi : InjOn (phase n) (ball c r) := (injOn_phase h).mono ball_subset_closedBall
  obtain ⟨ho, g, hg, hn, hgf, hfg⟩ := Riem.exists_holomorphic_inverse isOpen_ball
    (differentiable_phase n).differentiableOn hi
  let U := phase n '' ball c r
  have hq : QcEmbedding U g 1 := (Hyp.qcEmbedding_one_of_biholomorphic isOpen_ball ho
    (differentiable_phase n).differentiableOn hg (mapsTo_image _ _) hn hgf hfg).2
  let G := Qc.extendByZero U g
  have hs : closedBall (phase n c) b ⊆ U :=
    (closedBall_subset_ball hb).trans (ball_subset_image hr h)
  have hm (x) (hx : x ∈ ball (phase n c) b) :
      G x ∈ piece c n r b ∧ phase n (G x) = x := by
    have hx' := hs (ball_subset_closedBall hx)
    rw [show G x = g x from Qc.extendByZero_eq hx']
    exact ⟨⟨hn hx', show phase n (g x) ∈ ball (phase n c) b by rwa [hfg hx']⟩, hfg hx'⟩
  have hc : closure (ball (phase n c) b) = closedBall (phase n c) b :=
    closure_ball _ (ha.trans hab).ne'
  rw [← extWidth_loopFamily_round_open (c := phase n c) ha hab]
  refine (extWidth_loopFamily_le_map (A' := piece c n r b \ E) (K' := E)
    (O' := piece c n r b) (Qc.qcEmbedding_extendByZero hq) one_pos
    (Qc.measurable_extendByZero ho hg.continuousOn) isOpen_ball
    (by rw [hc]; exact isCompact_closedBall _ _) (by rw [hc]; exact hs)
    (sdiff_subset.trans (ball_subset_closedBall.trans hs)) (Or.inr sdiff_subset)
    ?_ ?_ ?_).trans (by simp)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz', heq⟩ := hm z hz.1
    refine ⟨hz', fun hE => hz.2 ?_⟩
    exact heq ▸ (show phase n (G z) ∈ closedBall (phase n c) a from (he hE).2)
  · intro z hz
    refine ⟨phase n z, (he hz).2, ?_⟩
    exact (Qc.extendByZero_eq (mem_image_of_mem (phase n) (he hz).1)).trans (hgf (he hz).1)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hm z hz).1

/-- Finite orbit estimates at each level. The outer disk of phase radius b is
covered by the branch, and the next parameter disk lands within radius a. -/
structure Scales (c : ℂ) where
  time : ℕ → ℕ
  radius : ℕ → ℝ
  inner : ℕ → ℝ
  outer : ℕ → ℝ
  pos : ∀ k, 0 < radius k
  inner_pos : ∀ k, 0 < inner k
  gap : ∀ k, inner k < outer k
  cover : ∀ k, outer k <
    (‖slope c (time k)‖ - error c (radius k) (time k)) * radius k
  step : ∀ k, (‖slope c (time k)‖ + error c (radius k) (time k)) * radius (k+1) ≤ inner k

namespace Scales

variable (D : Scales c)

/-- The explicit parameter domains, before any relative connectivity assumption. -/
def domain (k : ℕ) := piece c (D.time k) (D.radius k) (D.outer k)

theorem slope_gt (k : ℕ) : error c (D.radius k) (D.time k) < ‖slope c (D.time k)‖ := by
  have h := ((D.inner_pos k).trans (D.gap k)).trans (D.cover k)
  exact sub_pos.mp (pos_of_mul_pos_left h (D.pos k).le)

theorem decreases (k : ℕ) : D.radius (k+1) < D.radius k := by
  have he := error_nonneg c (D.pos k).le (D.time k)
  have h := (D.step k).trans_lt ((D.gap k).trans (D.cover k))
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ h) (sub_pos.mpr (D.slope_gt k)).le
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (D.pos _).le

/-- The scale inequality controls even the entire next closed parameter disk.
This allows us to enlarge a pullback to improve its relative connectivity. -/
theorem next_ball_in_inner (k : ℕ) : closedBall c (D.radius (k+1)) ⊆
    pullback c (D.time k) (D.radius k) (closedBall (phase (D.time k) c) (D.inner k)) := by
  intro z hz'
  have hball := closedBall_subset_ball (D.decreases k) hz'
  refine ⟨hball, mem_closedBall.mpr ?_⟩
  refine (dist_upper _ (ball_subset_closedBall hball) (mem_closedBall_self (D.pos k).le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz')
    (add_nonneg (norm_nonneg _) (error_nonneg c (D.pos k).le _))).trans (D.step k)

theorem next_in_inner (k : ℕ) : closure (D.domain (k+1)) ⊆
    pullback c (D.time k) (D.radius k) (closedBall (phase (D.time k) c) (D.inner k)) :=
  (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall).trans
    (D.next_ball_in_inner k)

theorem strict_nesting (k : ℕ) : closure (D.domain (k+1)) ⊆ D.domain k :=
  fun _ hz => ⟨(D.next_in_inner k hz).1, closedBall_subset_ball (D.gap k) (D.next_in_inner k hz).2⟩

/-- The restriction to the annulus between the two phase radii is a proper
one-sheeted map onto that annulus. The source lies inside the nest ring. -/
theorem annular_branch (k : ℕ) :
    let W := ball (phase (D.time k) c) (D.outer k) \ closedBall (phase (D.time k) c) (D.inner k)
    let A := pullback c (D.time k) (D.radius k) W
    A ⊆ D.domain k \ closure (D.domain (k+1)) ∧
      ProperHolomorphic (phase (D.time k)) A W ∧ SurjOn (phase (D.time k)) A W ∧
      ∀ w : ℂ, {t ∈ A | phase (D.time k) t = w}.encard ≤ (1 : ℕ) := by
  dsimp only
  refine ⟨fun _ hz => ⟨⟨hz.1, hz.2.1⟩, fun hn => hz.2.2 (D.next_in_inner k hn).2⟩,
    proper_pullback (D.pos k) (D.slope_gt k) (isOpen_ball.sdiff isClosed_closedBall)
      (sdiff_subset.trans (ball_subset_ball (D.cover k).le))⟩

theorem connected_domain (k : ℕ) : IsConnected (D.domain k) := by
  have hi : InjOn (phase (D.time k)) (ball c (D.radius k)) :=
    (injOn_phase (D.slope_gt k)).mono ball_subset_closedBall
  obtain ⟨_, g, hg, hn, hgf, hfg⟩ := Riem.exists_holomorphic_inverse isOpen_ball
    (differentiable_phase _).differentiableOn hi
  have hs := (ball_subset_ball (D.cover k).le).trans
    (ball_subset_image (D.pos k) (D.slope_gt k))
  have eq : D.domain k = g '' ball (phase (D.time k) c) (D.outer k) := by
    ext z
    constructor
    · intro hz
      exact ⟨_, hz.2, hgf hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hn (hs hw), ?_⟩
      exact show phase (D.time k) (g w) ∈ ball (phase (D.time k) c) (D.outer k) by
        rwa [hfg (hs hw)]
  rw [eq]
  have hconn : IsConnected (ball (phase (D.time k) c) (D.outer k)) :=
    ⟨⟨_, mem_ball_self ((D.inner_pos k).trans (D.gap k))⟩, (convex_ball _ _).isPreconnected⟩
  exact hconn.image g (hg.continuousOn.mono hs)

variable {S : Set ℂ}

/-- Relative connectivity is the remaining topological input. -/
def nest (hS : ∀ k, IsConnected (D.domain k ∩ S)) : ConnectedNest S c where
  piece := D.domain
  open_piece k :=
    isOpen_ball.inter (isOpen_ball.preimage (differentiable_phase (D.time k)).continuous)
  contains k := by
    refine ⟨mem_ball_self (D.pos k), ?_⟩
    change phase (D.time k) c ∈ ball (phase (D.time k) c) (D.outer k)
    exact mem_ball_self ((D.inner_pos k).trans (D.gap k))
  connected := hS
  compact_closure k := (isBounded_ball.subset
    (show D.domain k ⊆ ball c (D.radius k) from inter_subset_left)).isCompact_closure
  nested k := subset_closure.trans (D.strict_nesting k)

theorem le_width (hS : ∀ k, IsConnected (D.domain k ∩ S)) (k : ℕ) :
    ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤
      extWidth volume ((D.nest hS).loops k) :=
  round_le_piece (D.pos k) (D.slope_gt k) (D.inner_pos k) (D.gap k) (D.cover k)
    (D.next_in_inner k)

/-- Any upper bound on the round phase modulus controls the width of a
level whose chart has no larger radius ratio. -/
theorem chart_le_of_bound (k : ℕ) {w : ℝ≥0∞}
    (hw : ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤ w)
    {K O : Set ℂ} (T : Qc.OpenRoundAnnulusChart K O)
    (hsize : T.R / T.r ≤ D.outer k / D.inner k) :
    extWidth volume (loopFamily (O \ K) K O) ≤ w := by
  rw [(Qc.openRoundAnnulus_join_le_and_loop_eq T.inner_pos T.inner_lt_outer
    T.compact_inner T.nonempty_inner T.isOpen_outer T.bounded_outer T.inner_subset_outer
    T.holomorphic T.injOn T.image_ring).2]
  exact le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (T.inner_pos.trans T.inner_lt_outer) T.inner_pos) hsize)
    (mul_pos (by norm_num) Real.pi_pos).le)) hw

/-- Comparison in the direction of VirtualComparison for a charted level.
Only a numerical comparison of the phase and chart radii remains here. -/
theorem chart_le_width (hS : ∀ k, IsConnected (D.domain k ∩ S)) (k : ℕ)
    {K O : Set ℂ} (T : Qc.OpenRoundAnnulusChart K O)
    (hsize : T.R / T.r ≤ D.outer k / D.inner k) :
    extWidth volume (loopFamily (O \ K) K O) ≤ extWidth volume ((D.nest hS).loops k) :=
  D.chart_le_of_bound k (D.le_width hS k) T hsize

end Scales

private theorem small_error (c : ℂ) (n : ℕ) (h : slope c n ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → error c r n < ‖slope c n‖ / 2 := by
  have hc (j : ℕ) : Continuous fun r => error c r j := by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      simp only [error]
      fun_prop
  have hz (j : ℕ) : error c 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [error, ih]
  have ho : IsOpen {r : ℝ | error c r n < ‖slope c n‖ / 2} :=
    isOpen_lt (hc n) continuous_const
  have h0 : error c 0 n < ‖slope c n‖ / 2 := by
    rw [hz]
    exact half_pos (norm_pos_iff.mpr h)
  obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp ho 0 h0
  exact ⟨δ, hd, fun r hr hr' => hs (by simpa [mem_ball, Real.dist_eq, abs_of_pos hr] using hr')⟩

/-- Choose the univalence radius r independently of the smaller radius d
that determines the phase image. The latter can be chosen after inspecting
the cuts outside the former. The next step is controlled by d. -/
theorem exists_scales_within (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (q : ℕ → ℝ) (hq : ∀ k, 1 < q k) (p : ℕ → ℝ → ℝ → Prop)
    (hp : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ r d : ℝ, 0 < r ∧ r < ε ∧ 0 < d ∧ d ≤ r ∧ p k r d) :
    ∃ D : Scales c, D.time = time ∧ ∀ k, D.outer k / D.inner k = q k ∧
      ∃ d : ℝ, 0 < d ∧ p k (D.radius k) d ∧ D.outer k = ‖slope c (time k)‖ * d / 4 ∧
        error c (D.radius k) (time k) < ‖slope c (time k)‖ / 2 := by
  have hpos (k : ℕ) := norm_pos_iff.mpr (hne k)
  have hq0 (k : ℕ) := zero_lt_one.trans (hq k)
  have chooseRadius (k : ℕ) (ε : ℝ) : ∃ v : ℝ × ℝ, 0 < ε →
      0 < v.1 ∧ v.1 < ε ∧ 0 < v.2 ∧ v.2 ≤ v.1 ∧ p k v.1 v.2 ∧
        error c v.1 (time k) < ‖slope c (time k)‖ / 2 := by
    by_cases hε : 0 < ε
    · obtain ⟨δ, hd, hs⟩ := small_error c _ (hne k)
      obtain ⟨r, d, hr, hlt, hd', hdr, hpr⟩ := hp k _ (lt_min_iff.mpr ⟨hε, hd⟩)
      exact ⟨(r, d), fun _ => ⟨hr, (lt_min_iff.mp hlt).1, hd', hdr, hpr,
        hs r hr (lt_min_iff.mp hlt).2⟩⟩
    · exact ⟨(0, 0), fun h => (hε h).elim⟩
  choose pick hPick using chooseRadius
  let v : ℕ → ℝ × ℝ := Nat.rec (pick 0 1) fun k x => pick (k+1) (x.2 / (8 * q k))
  let r (k : ℕ) := (v k).1
  let d (k : ℕ) := (v k).2
  have hd (k : ℕ) : 0 < d k := by
    induction k with
    | zero => exact (hPick 0 1 zero_lt_one).2.2.1
    | succ k ih =>
      exact (hPick (k+1) (d k / (8 * q k)) (div_pos ih (mul_pos (by norm_num) (hq0 k)))).2.2.1
  have step (k : ℕ) := hPick (k+1) (d k / (8 * q k))
    (div_pos (hd k) (mul_pos (by norm_num) (hq0 k)))
  have good (k : ℕ) : d k ≤ r k ∧ p k (r k) (d k) ∧
      error c (r k) (time k) < ‖slope c (time k)‖ / 2 := by
    cases k with
    | zero => exact (hPick 0 1 zero_lt_one).2.2.2
    | succ k => exact (step k).2.2.2
  have hr (k : ℕ) : 0 < r k := (hd k).trans_le (good k).1
  let b (k : ℕ) := ‖slope c (time k)‖ * d k / 4
  have hb (k : ℕ) : 0 < b k := div_pos (mul_pos (hpos k) (hd k)) (by norm_num)
  refine ⟨⟨time, r, fun k => b k / q k, b, hr, fun k => div_pos (hb k) (hq0 k),
    fun k => div_lt_self (hb k) (hq k), ?_, ?_⟩, rfl, ?_⟩
  · intro k
    unfold b
    have hm := mul_le_mul_of_nonneg_left (good k).1 (hpos k).le
    nlinarith only [hm, mul_lt_mul_of_pos_right (good k).2.2 (hr k), mul_pos (hpos k) (hr k)]
  · intro k
    have hs : r (k+1) < d k / (8 * q k) := (step k).2.1
    calc
      _ ≤ 2 * ‖slope c (time k)‖ * (d k / (8 * q k)) :=
        mul_le_mul (by linarith only [(good k).2.2, hpos k]) hs.le (hr (k+1)).le
          (mul_nonneg (by norm_num) (hpos k).le)
      _ = b k / q k := by unfold b; ring
  · intro k
    refine ⟨?_, d k, hd k, (good k).2.1, rfl, (good k).2.2⟩
    change b k / (b k / q k) = q k
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (hb k).ne']

/-- Match prescribed radius ratios at noncritical parameter times. The predicate
p lets the caller retain any extra condition available at arbitrarily small
radii, for example relative connectivity. Taking p to be True constructs the
plane domains without that extra hypothesis. -/
theorem exists_scales (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (q : ℕ → ℝ) (hq : ∀ k, 1 < q k) (p : ℕ → ℝ → Prop)
    (hp : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ p k r) :
    ∃ D : Scales c, D.time = time ∧
      ∀ k, p k (D.radius k) ∧ D.outer k = ‖slope c (time k)‖ * D.radius k / 4 ∧
        D.outer k / D.inner k = q k := by
  obtain ⟨D, ht, hs⟩ := exists_scales_within time hne q hq (fun k r d => p k r ∧ d = r)
    (fun k ε hε => by
      obtain ⟨r, hr, hlt, hpr⟩ := hp k ε hε
      exact ⟨r, r, hr, hlt, hr, le_rfl, hpr, rfl⟩)
  refine ⟨D, ht, fun k => ?_⟩
  obtain ⟨hq', d, _, ⟨hpr, rfl⟩, hb, _⟩ := hs k
  exact ⟨hpr, hb, hq'⟩

/-- Given level charts and noncritical times, arbitrarily small relatively
connected critical-orbit pieces suffice. The conclusion uses the actual
nest loops and the actual marked level family, with comparison constant one. -/
theorem exists_comparison_nest {S : Set ℂ} {K O : ℕ → Set ℂ}
    (T : ∀ k, Qc.OpenRoundAnnulusChart (K k) (O k))
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (hconn : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      IsConnected (piece c (time k) r (‖slope c (time k)‖ * r / 4) ∩ S)) :
    ∃ N : ConnectedNest S c, (∀ k, closure (N.piece (k+1)) ⊆ N.piece k) ∧
      ∀ k, extWidth volume (loopFamily (O k \ K k) (K k) (O k)) ≤
        extWidth volume (N.loops k) := by
  obtain ⟨D, ht, hd⟩ := exists_scales time hne (fun k => (T k).R / (T k).r)
    (fun k => (one_lt_div (T k).inner_pos).mpr (T k).inner_lt_outer)
    (fun k r => IsConnected (piece c (time k) r (‖slope c (time k)‖ * r / 4) ∩ S)) hconn
  have hS (k : ℕ) : IsConnected (D.domain k ∩ S) := by
    unfold Scales.domain
    rw [ht, (hd k).2.1]
    exact (hd k).1
  exact ⟨D.nest hS, D.strict_nesting,
    fun k => D.chart_le_width hS k (T k) (hd k).2.2.ge⟩

end

end MLC.Foundations.Form.PhaseDisk
