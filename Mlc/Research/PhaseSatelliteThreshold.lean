import Mlc.Research.PhaseSatelliteOverlap
import Mlc.Research.LevelGeometry

/-!
# Satellite chains from the actual rotation thresholds

The data concern successive windows only. The chord of the next
central multiplier is compared with the current cutoff. No estimate
on either ordinary multiplier at the limit is required.
-/

open Set Metric Topology Filter MeasureTheory MLC.Quadratic MLC.Research
open MLC.Foundations.Form.PhaseDisk

namespace MLC.Quadratic.SatelliteLimits

noncomputable section

namespace Root

/-- The threshold is strict in the principal rotation angle, including
at the maximal allowed cutoff. -/
theorem chord_lt_iff (A : Root) {δ : ℝ} (hd : δ ∈ Ioc (0 : ℝ) 1) :
    dist A.central 1 < δ ↔ |A.central.arg| < Real.arccos (1 - δ ^ 2 / 2) := by
  have hu : ‖A.central‖ = 1 := A.norm_one
  have hs := Complex.norm_sub_one_sq_eq_of_norm_eq_one hu
  have hc := Complex.norm_mul_cos_arg A.central
  rw [hu, one_mul] at hc
  have hb : 1 / 2 ≤ 1 - δ ^ 2 / 2 := by nlinarith [hd.1, hd.2]
  have he := Real.strictAntiOn_cos.lt_iff_gt
    (show Real.arccos (1 - δ ^ 2 / 2) ∈ Icc 0 Real.pi from
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (show |A.central.arg| ∈ Icc 0 Real.pi from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩)
  rw [Real.cos_arccos (by linarith) (by nlinarith [sq_nonneg δ]), Real.cos_abs, hc] at he
  rw [dist_eq_norm, ← he, ← sq_lt_sq₀ (norm_nonneg _) hd.1.le, hs]
  constructor <;> intro h <;> linarith only [h]

/-- A nontrivial root of unity turns through at least one full turn
in q steps, in absolute value. -/
theorem angle_lower (A : Root) : 2 * Real.pi ≤ A.q * |A.central.arg| := by
  have hex := Complex.norm_mul_exp_arg_mul_I A.central
  rw [show ‖A.central‖ = 1 from A.norm_one, Complex.ofReal_one, one_mul] at hex
  have hpow : Complex.exp (A.q * (A.central.arg * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hex]
    exact A.hroot.pow_eq_one
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hpow
  have hi : (A.q : ℝ) * A.central.arg = m * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hm
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hi
    have hq : (0 : ℝ) < A.q := by exact_mod_cast (show 0 < A.q from lt_trans zero_lt_one A.hq)
    have ha := (mul_eq_zero.mp hi).resolve_left hq.ne'
    rw [ha, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hex
    exact A.hroot.ne_one A.hq hex.symm
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast (show 1 ≤ |m| from abs_pos.mpr hm0)
  have he := congrArg abs hi
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
    abs_of_pos (mul_pos two_pos Real.pi_pos)] at he
  rw [he]
  exact le_mul_of_one_le_left (by positivity) hm1

theorem six_lt_order (A : Root) (h : dist A.central 1 < 1) : 6 < A.q := by
  have ht := (A.chord_lt_iff ⟨zero_lt_one, le_rfl⟩).mp h
  rw [show (1 : ℝ) - 1 ^ 2 / 2 = 1 / 2 by norm_num, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at ht
  by_contra! hle
  have hq : (A.q : ℝ) ≤ 6 := by exact_mod_cast hle
  nlinarith [A.angle_lower, mul_le_mul_of_nonneg_right hq (abs_nonneg A.central.arg)]

end Root

namespace Window

abbrev cut (V : Window) := V.A.chart.cut V.ρ V.δ

/-- All source balls and cut closures in this argument are relative to M. -/
abbrev source (V : Window) := ball V.A.base V.ρ

theorem base_mem_cut (V : Window) : V.A.base ∈ V.cut := by
  obtain ⟨x, hx, he⟩ := (V.A.chart.cut_of_barrier V.A.hn V.A.hq V.A.hroot
    V.hρ V.hr V.hδ.1 V.barrier).2.2.1
  exact (Subtype.ext he : x = V.A.base) ▸ hx

theorem cut_preconnected (V : Window) : IsPreconnected V.cut :=
  (V.A.chart.cut_of_barrier V.A.hn V.A.hq V.A.hroot V.hρ V.hr V.hδ.1 V.barrier).2.1

theorem cut_subset_source (V : Window) : V.cut ⊆ V.source := fun _ hx => hx.1

theorem closure_source_le (V : Window) {x : MandelbrotSet} (hx : x ∈ closure V.source) :
    dist (x : ℂ) V.A.base ≤ V.ρ :=
  show dist x V.A.base ≤ V.ρ from
    mem_closedBall.mp (closure_minimal ball_subset_closedBall isClosed_closedBall hx)

/-- Strict offset control rules out the cutoff sphere. No strict nesting
of the source balls or uniform margin in the thresholds is needed. -/
theorem mem_cut_of_closure (V : Window) {x : MandelbrotSet} (hx : x ∈ closure V.source)
    (ho : V.A.chart.offset x < V.δ) : x ∈ V.cut :=
  ⟨lt_of_le_of_ne (V.closure_source_le hx) (fun he => ho.asymm (V.barrier x he)), ho⟩

end Window

/-- A sequence of actual child cycles with nested source balls. Only
the next centre and the next central multiplier are tested at each step. -/
structure ChordChain (W : ℕ → Window) : Prop where
  child : ∀ k, (W k).A.Child (W (k+1)).A
  nested : ∀ k, (W (k+1)).source ⊆ (W k).source
  limb : ∀ k, (W (k+1)).A.base ∈ (W k).A.limb
  chord : ∀ k, dist (W (k+1)).A.central 1 < (W k).δ

namespace ChordChain

variable {W : ℕ → Window} {x : MandelbrotSet} {k j : ℕ}

theorem order (h : ChordChain W) (k : ℕ) : 6 < (W (k+1)).A.q :=
  (W (k+1)).A.six_lt_order ((h.chord k).trans_le (W k).hδ.2)

theorem sources (h : ChordChain W) : Antitone (fun k => (W k).source) :=
  antitone_nat_of_succ_le h.nested

theorem base_mem_source (h : ChordChain W) (hkj : k ≤ j) :
    (W j).A.base ∈ (W k).source :=
  h.sources hkj (mem_ball_self (W j).hρ)

/-- The old cycle of the child has too large a period to persist
at the parent centre. Thus each later ball excludes that centre. -/
theorem base_not_mem (h : ChordChain W) (hkj : k < j) :
    (W k).A.base ∉ (W j).source := by
  intro hm
  have hb := h.sources (show k+1 ≤ j from hkj) hm
  exact (h.child k).ne_parent (c := ((W k).A.base : ℂ))
    ⟨mem_ball_self (W k).A.chart.r_pos, (mem_ball.mp hb).trans (W (k+1)).hr⟩ rfl

/-- A convergent subsequence exists by compactness. Two close terms
force a small later radius, which then traps the whole remaining tail. -/
theorem exists_limit (h : ChordChain W) :
    ∃ y : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 y) := by
  let _ : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.mp isCompact_mandelbrot
  obtain ⟨y, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun i => (W i).A.base)
  refine ⟨y, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, hn⟩ := Metric.tendsto_atTop.mp ht (ε / 3) (by positivity)
  have h₁ : dist (W (φ N)).A.base y < ε / 3 := hn N le_rfl
  have h₂ : dist (W (φ (N+1))).A.base y < ε / 3 := hn (N+1) (Nat.le_succ _)
  have hr : (W (φ (N+1))).ρ ≤ dist (W (φ N)).A.base (W (φ (N+1))).A.base :=
    le_of_not_gt (fun e => h.base_not_mem (hφ (Nat.lt_succ_self N)) (mem_ball.mpr e))
  have hd := dist_triangle (W (φ N)).A.base y (W (φ (N+1))).A.base
  rw [dist_comm y] at hd
  filter_upwards [eventually_ge_atTop (φ (N+1))] with i hi
  exact (dist_triangle (W i).A.base (W (φ (N+1))).A.base y).trans_lt
    (by linarith [mem_ball.mp (h.base_mem_source hi)])

theorem radii (h : ChordChain W) : Tendsto (fun i => (W i).ρ) atTop (𝓝 0) := by
  obtain ⟨y, ht⟩ := h.exists_limit
  have hd := ht.dist (ht.comp (tendsto_add_atTop_nat 1))
  rw [dist_self] at hd
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun i => (W (i+1)).hρ.le) (fun i =>
      le_of_not_gt fun e => h.base_not_mem (Nat.lt_succ_self i) (mem_ball.mpr e))

/-- At the child centre the old rotation coordinate equals the
ordinary unit multiplier, even though the centre is off its own limb. -/
theorem next_mem (h : ChordChain W) (k : ℕ) : (W (k+1)).A.base ∈ (W k).cut := by
  have he : cycleMap (W (k+1)).A.ζ (W (k+1)).A.n (W (k+1)).A.base =
      (W (k+1)).A.central := by
    have hn := (W (k+1)).A.norm_one
    rw [cycleMap_of_le (by rw [(W (k+1)).A.chart.zeta, hn]), (W (k+1)).A.chart.zeta]
    rfl
  refine ⟨h.base_mem_source (Nat.le_succ _), ?_⟩
  change (W k).A.chart.offset (W (k+1)).A.base < (W k).δ
  rw [(h.child k).offset_eq (h.limb k) (mem_ball_self (W (k+1)).A.chart.r_pos), he]
  exact h.chord k

private theorem overlap (h : ChordChain W) (hkj : k < j)
    (hx : x ∈ closure (W j).cut) : (x : ℂ) ∈ (W k).A.overlap (W (k+1)).A := by
  have hs (i : ℕ) (hi : i ≤ j) : (x : ℂ) ∈ ball ((W i).A.base : ℂ) (W i).A.r :=
    ((W i).closure_source_le (closure_mono
      ((W j).cut_subset_source.trans (h.sources hi)) hx)).trans_lt (W i).hr
  exact ⟨hs k hkj.le, hs (k+1) hkj⟩

/-- Every later closed cut stays on this limb. Adjacent cuts meet
at the child centre, so the limb flag propagates by connectedness. -/
theorem closure_subset_limb (h : ChordChain W) (hkj : k < j) :
    closure (W j).cut ⊆ (W k).A.limb := by
  induction j, hkj using Nat.le_induction with
  | base =>
    intro y hy
    exact ((h.child k).limb_iff (W (k+1)).cut_preconnected.closure
      (fun _ hz => h.overlap (Nat.lt_succ_self k) hz) hy
      (subset_closure (W (k+1)).base_mem_cut)).mpr (h.limb k)
  | succ j hj ih =>
    intro y hy
    have hb := ih (subset_closure (h.next_mem j))
    exact ((h.child k).limb_iff (W (j+1)).cut_preconnected.closure
      (fun _ hz => h.overlap (Nat.lt_succ_of_lt hj) hz) hy
      (subset_closure (W (j+1)).base_mem_cut)).mpr hb

/-- The entire closure lies in the original cut two or more steps
back. Only for adjacent levels do we use the centre separately. -/
theorem closure_subset_cut (h : ChordChain W) (hkj : k + 1 < j) :
    closure (W j).cut ⊆ (W k).cut := by
  intro y hy
  have ha := h.closure_subset_limb (Nat.lt_of_succ_lt hkj) hy
  have hb := h.closure_subset_limb hkj hy
  exact (W k).mem_cut_of_closure
    (closure_mono ((W j).cut_subset_source.trans (h.sources (by omega : k ≤ j))) hy)
    (((h.child k).offset_on_limbs ha hb).trans_lt (h.chord k))

theorem later_mem (h : ChordChain W) (hkj : k < j) : (W j).A.base ∈ (W k).cut := by
  rcases (show k+1 ≤ j from hkj).eq_or_lt with he | he
  · rw [← he]
    exact h.next_mem k
  exact h.closure_subset_cut he (subset_closure (W j).base_mem_cut)

/-- For any given limit of the centres, the offsets are exact and
the strict tests hold at every level. -/
theorem at_limit (h : ChordChain W) (ht : Tendsto (fun i => (W i).A.base) atTop (𝓝 x))
    (k : ℕ) : x ∈ (W k).cut ∧ x ∈ (W k).A.limb ∧
      (W k).A.chart.offset x = dist (W (k+1)).A.central 1 := by
  have hx : x ∈ closure (W (k+2)).cut := mem_closure_of_tendsto ht <|
    (eventually_gt_atTop (k+2)).mono fun _ hi => h.later_mem hi
  have ha := h.closure_subset_limb (by omega : k < k+2) hx
  have hb := h.closure_subset_limb (Nat.lt_succ_self (k+1)) hx
  exact ⟨h.closure_subset_cut (Nat.lt_succ_self (k+1)) hx, ha,
    (h.child k).offset_on_limbs ha hb⟩

/-- Conversely, given a common target, child centre membership
follows from the connected child cut, and the exact formula forces
the chord inequality. -/
theorem of_mem (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hn : ∀ k, (W (k+1)).source ⊆ (W k).source)
    (hx : ∀ k, x ∈ (W k).cut ∧ x ∈ (W k).A.limb) : ChordChain W := by
  refine ⟨hc, hn, fun k => ?_, fun k => ?_⟩
  · refine ((hc k).limb_iff (W (k+1)).cut_preconnected ?_
      (W (k+1)).base_mem_cut (hx (k+1)).1).mpr (hx k).2
    intro y hy
    have hs := (W (k+1)).cut_subset_source hy
    exact ⟨(mem_ball.mp (hn k hs)).trans (W k).hr, (mem_ball.mp hs).trans (W (k+1)).hr⟩
  · exact ((hc k).offset_on_limbs (hx k).2 (hx (k+1)).2).symm.trans_lt (hx k).1.2

/-- To identify a specified parameter with the limit, it suffices that
it lie in arbitrarily late source balls. No limb test at x is needed. -/
theorem tendsto_iff (h : ChordChain W) :
    Tendsto (fun i => (W i).A.base) atTop (𝓝 x) ↔ ∃ᶠ i in atTop, x ∈ (W i).source := by
  constructor
  · intro ht
    exact (Eventually.of_forall fun k =>
      (W k).cut_subset_source (h.at_limit ht k).1).frequently
  intro hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.radii.eventually_lt_const hε] with i hi
  obtain ⟨j, hj, hij⟩ := (hx.and_eventually (eventually_ge_atTop i)).exists
  rw [dist_comm]
  exact (mem_ball.mp (h.sources hij hj)).trans hi

theorem tendsto_of_mem (h : ChordChain W) (hx : ∀ k, x ∈ (W k).cut) :
    Tendsto (fun i => (W i).A.base) atTop (𝓝 x) :=
  h.tendsto_iff.mpr (Eventually.of_forall fun i => (W i).cut_subset_source (hx i)).frequently

theorem iff_unique_target (hc : ∀ k, (W k).A.Child (W (k+1)).A)
    (hn : ∀ k, (W (k+1)).source ⊆ (W k).source) :
    ChordChain W ↔ ∃! y : MandelbrotSet, ∀ k, y ∈ (W k).cut ∧ y ∈ (W k).A.limb := by
  constructor
  · intro h
    obtain ⟨y, ht⟩ := h.exists_limit
    exact ⟨y, fun k => ⟨(h.at_limit ht k).1, (h.at_limit ht k).2.1⟩,
      fun z hz => tendsto_nhds_unique (h.tendsto_of_mem fun k => (hz k).1) ht⟩
  · rintro ⟨y, hy, _⟩
    exact of_mem hc hn hy

end ChordChain

/-- Select actual cuts at arbitrarily small scales. The caller may
restrict to any cofinal set of successful indices. In particular the
choice need not be certified by scalar multiplier bounds. -/
theorem Window.comparison_of_cuts_at {W : ℕ → Window} {x : MandelbrotSet} {I : Set ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, i ∈ I ∧ (W i).ρ < ε ∧ x ∈ (W i).cut)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x) (φ : ℕ → ℕ),
      D.time = time ∧ ∀ k, k < φ k ∧ φ k ∈ I ∧ (W (φ k)).Piece (N.piece k) ∧
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball (x : ℂ) (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  let Q (k : ℕ) (U : Set ℂ) := ∃ i > k, i ∈ I ∧ (W i).Piece U
  have hp (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ U ⊆ ball (x : ℂ) ε ∧
        IsConnected (U ∩ MandelbrotSet) ∧ Q k U := by
    obtain ⟨i, ⟨hi, hr, hx⟩, hk⟩ :=
      ((h _ (half_pos hε)).and_eventually (eventually_gt_atTop k)).exists
    obtain ⟨U, hu, hy, hc, hs, hcon, ht, hf⟩ := (W i).A.lift_cut (W i).hρ
      (W i).hr (W i).hδ.1 (W i).barrier hx
    refine ⟨U, hu, hy, ?_, hcon, i, hk, hi, hc, hs, ht, hf⟩
    intro z hz
    have hd := hx.1
    rw [dist_comm] at hd
    exact mem_ball.mpr ((dist_triangle z ((W i).A.base : ℂ) x).trans_lt
      ((add_lt_add (mem_ball.mp (hs hz)) hd).trans (by linarith)))
  obtain ⟨D, N, ht, hs⟩ := comparison_of_pieces (S := MandelbrotSet) Q hp time hne
    L.width L.width_pos
  choose φ hφ using fun k => (hs k).1
  refine ⟨D, N, φ, ht, fun k => ⟨(hφ k).1, (hφ k).2.1, (hφ k).2.2, ?_⟩⟩
  rw [L.modulus_eq]
  exact (hs k).2

namespace ChordChain

variable {W : ℕ → Window} {x : MandelbrotSet}

/-- A strict inclusion of plane pieces respects the chain order.
The same positive index cannot recur, as that would give a nonempty
clopen trace missing the initial centre. -/
theorem index_lt (h : ChordChain W) {i j : ℕ} {U V : Set ℂ} (hi : 0 < i)
    (hu : (W i).Piece U) (hv : (W j).Piece V) (hs : closure V ⊆ U) : i < j := by
  by_contra! hle
  rcases hle.eq_or_lt with he | hj
  · subst j
    have hcl : IsClosed (W i).cut := by
      apply isClosed_of_closure_subset
      calc
        closure (W i).cut = closure (Subtype.val ⁻¹' V : Set MandelbrotSet) := by rw [hv.2.2.1]
        _ ⊆ Subtype.val ⁻¹' closure V := continuous_subtype_val.closure_preimage_subset V
        _ ⊆ Subtype.val ⁻¹' U := preimage_mono hs
        _ = (W i).cut := hu.2.2.1
    have ho : IsOpen (W i).cut := ((W i).A.chart.cut_of_barrier (W i).A.hn
      (W i).A.hq (W i).A.hroot (W i).hρ (W i).hr (W i).hδ.1 (W i).barrier).1
    let _ : PreconnectedSpace MandelbrotSet :=
      isPreconnected_iff_preconnectedSpace.mp isConnected_mandelbrot_set.isPreconnected
    have hall := (show IsClopen (W i).cut from ⟨hcl, ho⟩).eq_univ ⟨_, (W i).base_mem_cut⟩
    exact h.base_not_mem hi ((W i).cut_subset_source (by rw [hall]; exact mem_univ _))
  · have hb : (W j).A.base ∈ (Subtype.val ⁻¹' U : Set MandelbrotSet) := hs (subset_closure hv.1)
    rw [hu.2.2.1] at hb
    exact h.base_not_mem hj ((W i).cut_subset_source hb)

/-- At the supplied limit, use any prescribed regular times and a
strictly increasing subsequence of the supplied charts. The indices
can be drawn from any specified cofinal set. -/
theorem comparison_at (h : ChordChain W) (ht : Tendsto (fun i => (W i).A.base) atTop (𝓝 x))
    {I : Set ℕ} (hI : ∃ᶠ i in atTop, i ∈ I)
    (time : ℕ → ℕ) (hne : ∀ k, slope x (time k) ≠ 0) (L : LevelTower) :
    ∃ (D : Scales x) (N : ConnectedNest MandelbrotSet x) (φ : ℕ → ℕ),
      D.time = time ∧ StrictMono φ ∧ ∀ k, φ k ∈ I ∧ (W (φ k)).Piece (N.piece k) ∧
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball (x : ℂ) (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧ L.modulus k ≤ extWidth volume (N.loops k) := by
  have hh (ε : ℝ) (he : 0 < ε) : ∃ᶠ i in atTop, i ∈ I ∧ (W i).ρ < ε ∧ x ∈ (W i).cut :=
    hI.and_eventually ((h.radii.eventually_lt_const he).and
      (Eventually.of_forall fun i => (h.at_limit ht i).1))
  obtain ⟨D, N, φ, htime, hs⟩ := Window.comparison_of_cuts_at hh time hne L
  refine ⟨D, N, φ, htime, strictMono_nat_of_lt_succ fun k => ?_, fun k => (hs k).2⟩
  exact h.index_lt (Nat.zero_le k |>.trans_lt (hs k).1) (hs k).2.2.1
    (hs (k+1)).2.2.1 (hs k).2.2.2.2.2.1

/-- Adjacent data alone supply a common limit and a constant-one
comparison for each tower, with the exact cut traces and frontiers. -/
theorem comparison (h : ChordChain W) :
    ∃ x : MandelbrotSet, Tendsto (fun i => (W i).A.base) atTop (𝓝 x) ∧
      (∀ k, x ∈ (W k).cut ∧ x ∈ (W k).A.limb) ∧
      ∀ L : LevelTower, ∃ (N : ConnectedNest MandelbrotSet x) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ k, (W (φ k)).Piece (N.piece k) ∧ closure (N.piece (k+1)) ⊆ N.piece k ∧
          L.modulus k ≤ extWidth volume (N.loops k) := by
  obtain ⟨x, ht⟩ := h.exists_limit
  refine ⟨x, ht, fun i => ⟨(h.at_limit ht i).1, (h.at_limit ht i).2.1⟩, fun L => ?_⟩
  obtain ⟨time, _, htime⟩ := exists_regular_times x
  obtain ⟨_, N, φ, _, hm, hs⟩ := h.comparison_at ht (I := univ)
    (Eventually.of_forall fun _ => mem_univ _).frequently time (fun k => (htime k).2.2) L
  exact ⟨N, φ, hm, fun k => ⟨(hs k).2.1, (hs k).2.2.2.2⟩⟩

end ChordChain

/-- The previously constructed examples meet the adjacent criteria. -/
theorem ChildChain.toChordChain {W : ℕ → Window} {x : MandelbrotSet} (h : ChildChain W x)
    (hl : ∀ k, x ∈ (W k).A.limb) : ChordChain W :=
  ChordChain.of_mem h.child
    (fun k _ hy => (h.nested k _ (ball_subset_closedBall hy)).1)
    (fun k => ⟨(h.close k).fits.mem_cut, hl k⟩)

/-- Conditional application to the virtual dictionary. Only parameters
with a supplied bounded virtual tower are at issue. No claim that the
dictionary constructs these satellite chains is made here. -/
theorem virtualComparison_of_chordChains (LG : LevelGeometry)
    (supply : ∀ c : MandelbrotSet, (c : ℂ) ∉ interior MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ L : LevelTower, LG.vlevels c = some L →
      ∀ B : ℝ, 0 < B → (∀ k, L.width k ≤ B) →
        ∃ W : ℕ → Window, ChordChain W ∧ ∃ᶠ k in atTop, c ∈ (W k).source) :
    LG.VirtualComparison := by
  rintro c hc hi hv B hB ⟨T, hT, hb⟩
  rw [LG.vtower_eq c] at hT
  obtain ⟨L, hL, he⟩ := Option.map_eq_some_iff.mp hT
  subst T
  let x : MandelbrotSet := ⟨c, hc⟩
  obtain ⟨W, h, hx⟩ := supply x hi hv L hL B hB hb
  obtain ⟨y, hy, _, hcmp⟩ := h.comparison
  have he : y = x := tendsto_nhds_unique hy (h.tendsto_iff.mpr hx)
  subst y
  obtain ⟨N, _, _, hs⟩ := hcmp L
  refine ⟨L, hL, N, 1, zero_lt_one, fun k => ?_⟩
  simpa only [ENNReal.ofReal_one, one_mul] using (hs k).2.2

end
end MLC.Quadratic.SatelliteLimits
