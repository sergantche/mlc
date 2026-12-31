import Mlc.Foundations.FQcPhaseCuts

/-! Test the comparison where a singleton cut is impossible. Also check
that testing each trace separately cannot justify a second removal. -/

open Set Metric MeasureTheory MLC.Research MLC.Foundations.Form.PhaseDisk

namespace PhaseCutChecks

theorem disk_comparison (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ N : ConnectedNest (closedBall (0 : ℂ) 1) 1, ∀ k,
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  let c : ↥(closedBall (0 : ℂ) 1) := ⟨1, by simp⟩
  refine CompatibleLevels.comparison_of_disk (c := c) (σ := Subtype.val)
    continuous_subtype_val id continuous_id (fun _ => rfl)
    (fun x hx => (hx ⟨x, rfl⟩).elim) (isCompact_closedBall _ _)
    (convex_closedBall _ _).isPreconnected ?_ w hw
  exact fun x hx => CompatibleLevels.re_lt_one_of_ne (mem_closedBall_zero_iff.mp x.property)
    (fun h => hx (Subtype.ext h))

/-- The same centre cannot be treated by the one-point criterion. -/
theorem disk_no_singleton {A : Set ℂ} (ho : IsOpen A) (hc : 1 ∈ A) :
    ¬ SeparatingCuts (closedBall 0 1) A (ball 1 1) := by
  intro h
  have hcl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simp
  have h0 := h.subset_of_open ho hc isOpen_ball ball_subset_closedBall
    (convex_ball _ _).isPreconnected hcl (mem_ball_self one_pos)
  simp at h0

private def square := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
private def top := {z : ℝ × ℝ | 0 < z.2}
private def bottom := {z : ℝ × ℝ | z.2 < 1 / 2 - |z.1|}

private lemma top_eq : frontier top ∩ square = (fun x => (x, (0 : ℝ))) '' Icc (-1 : ℝ) 1 := by
  change frontier (Prod.snd ⁻¹' Ioi (0 : ℝ)) ∩ square = _
  rw [← isOpenMap_snd.preimage_frontier_eq_frontier_preimage continuous_snd, frontier_Ioi]
  ext ⟨x,y⟩
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h, _⟩
    exact ⟨x, h, rfl, rfl⟩
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨rfl, hu, by norm_num⟩

private lemma bottom_eq :
    frontier bottom ∩ square = (fun x => (x, 1 / 2 - |x|)) '' Icc (-1 : ℝ) 1 := by
  have ho : IsOpen bottom := isOpen_lt continuous_snd (continuous_const.sub continuous_fst.abs)
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hf, hx, _⟩
    have h : y = 1 / 2 - |x| :=
      frontier_lt_subset_eq continuous_snd (continuous_const.sub continuous_fst.abs) hf
    exact ⟨x, hx, Prod.ext rfl h.symm⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [ho.frontier_eq]
    have h := abs_le.mpr hu
    refine ⟨⟨?_, lt_irrefl (1 / 2 - |u|)⟩, hu, ?_⟩
    · let g (y : ℝ) := (u, y)
      have hg : Continuous g := continuous_const.prodMk continuous_id
      have hs : g '' Iio (1 / 2 - |u|) ⊆ bottom := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy
      apply closure_mono hs
      apply image_closure_subset_closure_image hg
      exact ⟨1 / 2 - |u|, by rw [closure_Iio]; exact self_mem_Iic, rfl⟩
    · constructor <;> linarith [abs_nonneg u]

/-- The square cut above the horizontal diameter and below the tent
y = 1/2 - |x| has two pieces. Both original frontier traces are connected. -/
theorem crossing_failure :
    ∃ S L K : Set (ℝ × ℝ), IsCompact S ∧ IsConnected S ∧ IsOpen L ∧ IsOpen K ∧
      IsConnected (frontier L ∩ S) ∧ IsConnected (frontier K ∩ S) ∧
      ¬ IsPreconnected ((S \ L) \ K) := by
  have hc : IsConnected (Icc (-1 : ℝ) 1) := isConnected_Icc (by norm_num)
  refine ⟨square, top, bottom, isCompact_Icc.prod isCompact_Icc, hc.prod hc,
    isOpen_lt continuous_const continuous_snd,
    isOpen_lt continuous_snd (continuous_const.sub continuous_fst.abs), ?_, ?_, ?_⟩
  · rw [top_eq]
    exact hc.image _ (by fun_prop)
  · rw [bottom_eq]
    exact hc.image _ (by fun_prop)
  · intro hp
    have hm : ((-1, 0) : ℝ × ℝ) ∈ (square \ top) \ bottom :=
      by norm_num [square, top, bottom]
    have hn : ((1, 0) : ℝ × ℝ) ∈ (square \ top) \ bottom :=
      by norm_num [square, top, bottom]
    have hcov : (square \ top) \ bottom ⊆ {z | z.1 < 0} ∪ {z | 0 < z.1} := by
      rintro ⟨x,y⟩ ⟨⟨_, hy⟩, h⟩
      change ¬ 0 < y at hy
      change ¬ y < 1 / 2 - |x| at h
      rcases lt_trichotomy x 0 with hl | rfl | hr
      · exact Or.inl hl
      · simp only [abs_zero, sub_zero] at h
        linarith
      · exact Or.inr hr
    obtain ⟨z, _, hl, hr⟩ := hp _ _ (isOpen_lt continuous_fst continuous_const)
      (isOpen_lt continuous_const continuous_fst) hcov ⟨_, hm, by norm_num⟩ ⟨_, hn, by norm_num⟩
    exact (show z.1 < 0 from hl).not_ge (show 0 < z.1 from hr).le

end PhaseCutChecks

#print axioms preconnected_sdiff_of_trace
#print axioms CompatibleLevels.closed_sides
#print axioms CompatibleLevels.open_sides
#print axioms CompatibleLevels.of_disks
#print axioms CompatibleLevels.eq_of_single_contact
#print axioms CompatibleLevels.of_touching_disks
#print axioms IsPreconnected.subset_of_closure_inter_subset
#print axioms CompatibleLevels.exists_piece
#print axioms CompatibleLevels.comparison_at
#print axioms CompatibleLevels.re_lt_one_of_ne
#print axioms CompatibleLevels.comparison_of_disk
#print axioms Scales.exists_nest_between
#print axioms Scales.domain_subset_gap
#print axioms PhaseCutChecks.disk_comparison
#print axioms PhaseCutChecks.disk_no_singleton
#print axioms PhaseCutChecks.crossing_failure
#print axioms isPreconnected_of_forall_pair
#print axioms frontier_lt_subset_eq
#print axioms convex_hyperplane
#print axioms convex_halfSpace_ge
