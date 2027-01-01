import Mlc.Foundations.FQcLevelCuts
import Mlc.Foundations.FQcPhaseSelection

/-!
# A comparison from separating level sets

Use finitely many strict inequalities on the parameter set S to obtain
the connected trace inside each parameter disk. Fit the critical-orbit
branch into this trace after choosing the disk. This allows a frontier
to cross an interior component of S along an arc.
-/

open Set Metric Topology Filter MeasureTheory MLC.Research

namespace MLC.Foundations.Form.PhaseDisk

/-- Fit the protected critical-orbit disks inside prescribed open pieces
at any regular times. Retain the geometric description Q of each piece. -/
theorem comparison_of_pieces {S : Set ℂ} {c : ℂ} (Q : ℕ → Set ℂ → Prop)
    (hpiece : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧
      U ⊆ ball c ε ∧ IsConnected (U ∩ S) ∧ Q k U)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ (D : Scales c) (N : ConnectedNest S c), D.time = time ∧ ∀ k,
      Q k (N.piece k) ∧ D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball c (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  let P (k : ℕ) (r d : ℝ) := ∃ U : Set ℂ, IsOpen U ∧ ball c d ⊆ U ∧
    U ⊆ ball c r ∧ IsConnected (U ∩ S) ∧ Q k U
  have hP (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ r d : ℝ, 0 < r ∧ r < ε ∧ 0 < d ∧ d ≤ r ∧ P k r d := by
    obtain ⟨U, ho, hc, hu, hn⟩ := hpiece k (ε / 2) (half_pos hε)
    obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp ho c hc
    exact ⟨ε / 2, min δ (ε / 2), half_pos hε, half_lt_self hε, lt_min hd (half_pos hε),
      min_le_right _ _, U, ho, (ball_subset_ball (min_le_left _ _)).trans hδ, hu, hn⟩
  obtain ⟨D, ht, hd⟩ := exists_scales_within time hne (fun k => Real.exp (2 * Real.pi / w k))
    (fun k => Real.one_lt_exp_iff.mpr (div_pos (by positivity) (hw k))) P hP
  have enlarge (k : ℕ) : ∃ U : Set ℂ, IsOpen U ∧ D.domain k ⊆ U ∧
      U ⊆ ball c (D.radius k) ∧ IsConnected (U ∩ S) ∧ Q k U := by
    obtain ⟨d, hd', ⟨U, ho, hu, hb, hn⟩, he, herr⟩ := (hd k).2
    exact ⟨U, ho, (D.domain_subset_gap k hd' (by rw [ht]; exact he)
      (by rw [ht]; exact herr)).trans hu, hb, hn⟩
  obtain ⟨N, hn⟩ := D.exists_nest_between_with Q enlarge
  exact ⟨D, N, ht, fun k => ⟨(hn k).1, (hn k).2.1, (hn k).2.2.1, (hn k).2.2.2.1,
    (D.reciprocal_le_of_ratio k (hw k) (hd k).1.ge).trans (hn k).2.2.2.2⟩⟩

end MLC.Foundations.Form.PhaseDisk

namespace MLC.Foundations.Form.PhaseDisk.CompatibleLevels

variable {S : Set ℂ} {ι : Type*} {h : ι → S → ℝ} {c : S}

/-- Positive sides containing c can be intersected finitely to avoid
any compact set of points separated from c. -/
theorem exists_piece (H : CompatibleLevels h) (hs : IsCompact S)
    (hp : IsPreconnected S) (hsep : ∀ x : S, x ≠ c → ∃ i, h i x < 0 ∧ 0 < h i c)
    {r : ℝ} (hr : 0 < r) :
    ∃ U : Set ℂ, IsOpen U ∧ (c : ℂ) ∈ U ∧ U ⊆ ball (c : ℂ) r ∧ IsConnected (U ∩ S) := by
  classical
  have hX : IsPreconnected (univ : Set S) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_val]
    exact hp
  have hK : IsCompact (univ : Set S) := by
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
    exact isCompact_univ
  let B : Set S := Subtype.val ⁻¹' ball (c : ℂ) r
  let L (i : {i // 0 < h i c}) := {x : S | h i x < 0}
  have cover : univ \ B ⊆ ⋃ i, L i := by
    intro x hx
    obtain ⟨i, hi, hc⟩ := hsep x (fun he => hx.2 (he.symm ▸
      (show c ∈ B from mem_ball_self hr)))
    exact mem_iUnion.mpr ⟨⟨i, hc⟩, hi⟩
  have hB : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  obtain ⟨s, hcov⟩ := (hK.diff hB).elim_finite_subcover L (fun i => isOpen_lt (H.cont i) continuous_const) cover
  let t := s.image Subtype.val
  let V : Set S := {x | ∀ i ∈ t, 0 < h i x}
  have hV : IsOpen V ∧ IsPreconnected V := H.open_sides hX t (fun _ => 0)
  have hcV : c ∈ V := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  have hVB : V ⊆ B := by
    intro x hx
    by_contra hn
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov ⟨mem_univ x, hn⟩)
    exact (hx i (Finset.mem_image_of_mem _ hi)).not_ge (le_of_lt hxi)
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp hV.1
  have eq : O ∩ ball (c : ℂ) r ∩ S = Subtype.val '' V := by
    ext z
    constructor
    · rintro ⟨⟨hz, _⟩, hzS⟩
      exact ⟨⟨z, hzS⟩, he ▸ (show (⟨z, hzS⟩ : S) ∈ Subtype.val ⁻¹' O from hz), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨show x ∈ Subtype.val ⁻¹' O by rwa [he], hVB hx⟩, x.property⟩
  have hcO : c ∈ Subtype.val ⁻¹' O := by rwa [he]
  refine ⟨O ∩ ball (c : ℂ) r, ho.inter isOpen_ball, ⟨hcO, mem_ball_self hr⟩, inter_subset_right, ?_⟩
  rw [eq]
  exact (show IsConnected V from ⟨⟨c, hcV⟩, hV.2⟩).image _ continuous_subtype_val.continuousOn

/-- At any given noncritical times obtain a single nest of strict
enlargements. Its kth width dominates the reciprocal of w k. -/
theorem comparison_at (H : CompatibleLevels h) (hs : IsCompact S)
    (hp : IsPreconnected S) (hsep : ∀ x : S, x ≠ c → ∃ i, h i x < 0 ∧ 0 < h i c)
    (time : ℕ → ℕ) (hne : ∀ k, slope c (time k) ≠ 0)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ (D : Scales c) (N : ConnectedNest S c), D.time = time ∧ ∀ k,
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball (c : ℂ) (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  obtain ⟨D, N, ht, hn⟩ := comparison_of_pieces (S := S) (c := (c : ℂ))
    (fun _ _ => True) (fun _ _ hε => by
      obtain ⟨U, ho, hc, hu, hn⟩ := H.exists_piece hs hp hsep hε
      exact ⟨U, ho, hc, hu, hn, trivial⟩) time hne w hw
  exact ⟨D, N, ht, fun k => (hn k).2⟩

/-- The right endpoint of the unit disk is exposed by the real part. -/
theorem re_lt_one_of_ne {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm z).trans hz) fun he => hne ?_
  have hr := (Complex.re_le_norm z).antisymm (hz.trans_eq he.symm)
  have hi := Complex.abs_re_eq_norm.mp ((abs_of_nonneg (by linarith : 0 ≤ z.re)).trans hr)
  exact Complex.ext (by simpa using he) (by simpa using hi)

/-- A disk coordinate with locally constant values off the disk gives
parallel chord cuts. Its real part must separate the chosen centre from
every other point. -/
theorem comparison_of_disk {σ : S → ℂ} (hσ : Continuous σ)
    (p : ↥(closedBall (0 : ℂ) 1) → S) (hp : Continuous p)
    (hinv : ∀ z, σ (p z) = z)
    (hloc : ∀ x, x ∉ range p → ∀ᶠ y in 𝓝 x, σ y = σ x)
    (hs : IsCompact S) (hconn : IsPreconnected S)
    (hpeak : ∀ x : S, x ≠ c → (σ x).re < (σ c).re)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ N : ConnectedNest S c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  let f (a : ℝ) (x : S) := (σ x).re - a
  have H : CompatibleLevels f := by
    refine of_touching_disks (fun a => (Complex.continuous_re.comp hσ).sub continuous_const) (fun _ => p) (fun _ => hp)
      (fun a x hx => (hloc x hx).mono fun y hy => by unfold f; rw [hy])
      (fun _ _ => Or.inl rfl) (fun b z => z.re - b)
      (fun a z => by unfold f; rw [hinv]) ?_ ?_
    · intro i a
      simp only [sub_eq_iff_eq_add]
      exact convex_hyperplane Complex.reLm.isLinear _
    · intro j b
      simp only [le_sub_iff_add_le]
      exact convex_halfSpace_ge Complex.reLm.isLinear _
  have sep (x : S) (hx : x ≠ c) : ∃ i, f i x < 0 ∧ 0 < f i c := by
    obtain ⟨t, hl, hu⟩ := exists_between (hpeak x hx)
    exact ⟨t, sub_neg.mpr hl, sub_pos.mpr hu⟩
  obtain ⟨time, _, ht⟩ := exists_regular_times c
  obtain ⟨_, N, _, hn⟩ := H.comparison_at hs hconn sep time (fun k => (ht k).2.2) w hw
  exact ⟨N, fun k => (hn k).2.2⟩

end MLC.Foundations.Form.PhaseDisk.CompatibleLevels
