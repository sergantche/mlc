import Mlc.Research.PlaneCuts
import Mlc.Foundations.FQcPhaseNest

/-!
# Opening the region left by parameter cuts at one scale

Discard enough open sets to cover the exterior of a parameter disk. Each
discarded set meets the compact connected parameter set along at most one
frontier point. A connected relative neighbourhood is needed only at such
points inside the disk. The centre need not have a connected local basis.

The enlarged pieces still contain the round pullbacks and fit in the
parameter disks, which preserves strict nesting and the width lower bound.
-/

open Set Metric MeasureTheory MLC.Research

namespace MLC.Foundations.Form.PhaseDisk

variable {S A B : Set ℂ} {c : ℂ}

/-- Every exterior point lies in an open cut missing the protected part A of S.
The last condition concerns one attached frontier point at this scale. -/
def SeparatingCuts (S A B : Set ℂ) : Prop :=
  ∀ x ∈ S \ B, ∃ (L : Set ℂ) (y : ℂ), x ∈ L ∧ IsOpen L ∧ Disjoint L (A ∩ S) ∧
    frontier L ∩ S ⊆ {y} ∧
    (y ∈ B ∩ S → ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ B ∧ IsConnected (V ∩ S))

/-- An obstruction to the cut criterion. A subset that stays preconnected
after any single deletion and meets A in at least two points must fit in B. -/
theorem SeparatingCuts.subset_of_punctured_preconnected (h : SeparatingCuts S A B)
    {T : Set ℂ} (ht : T ⊆ S) (hT : IsPreconnected T)
    (hp : ∀ y, IsPreconnected (T \ {y}))
    (hne : (A ∩ T).Nontrivial) : T ⊆ B := by
  intro x hx
  by_contra hn
  obtain ⟨L, y, hxl, ho, hd, hf, _⟩ := h x ⟨ht hx, hn⟩
  obtain ⟨z, hz, hzy⟩ := hne.exists_ne y
  have outside : z ∉ L := fun hL => disjoint_left.mp hd hL ⟨hz.1, ht hz.2⟩
  have cover : T \ {y} ⊆ L ∪ (closure L)ᶜ := by
    intro w hw
    by_cases hwL : w ∈ L
    · exact Or.inl hwL
    · exact Or.inr fun hw' => hw.2 (hf ⟨by rw [ho.frontier_eq]; exact ⟨hw', hwL⟩, ht hw.1⟩)
  have hdis : Disjoint L (closure L)ᶜ :=
    disjoint_left.mpr fun _ hw hcl => hcl (subset_closure hw)
  by_cases hxy : x = y
  · have hsub : T ⊆ L ∪ (closure L)ᶜ := by
      intro w hw
      by_cases hwy : w = y
      · exact Or.inl ((hxy.trans hwy.symm) ▸ hxl)
      · exact cover ⟨hw, hwy⟩
    rcases hT.subset_or_subset ho isClosed_closure.isOpen_compl hdis hsub with h' | h'
    · exact outside (h' hz.2)
    · exact h' hx (subset_closure hxl)
  · rcases (hp y).subset_or_subset ho isClosed_closure.isOpen_compl hdis cover with h' | h'
    · exact outside (h' ⟨hz.2, hzy⟩)
    · exact h' ⟨hx, hxy⟩ (subset_closure hxl)

/-- Enlarge A inside B with connected intersection with S. The argument
applies even if A itself has disconnected intersection with S. -/
theorem SeparatingCuts.exists_open_between (h : SeparatingCuts S A B)
    (hs : IsCompact S) (hconn : IsPreconnected S) (ha : IsOpen A) (hb : IsOpen B)
    (hab : A ⊆ B) (hc : c ∈ A ∩ S) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ U ⊆ B ∧ IsConnected (U ∩ S) := by
  classical
  choose L y hL using fun x : ↥(S \ B) => h x x.property
  obtain ⟨t, ht⟩ := (hs.diff hb).elim_finite_subcover L
    (fun i => (hL i).2.1) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hL ⟨x, hx⟩).1⟩)
  let C := S \ ⋃ i ∈ t, L i
  have hAC : A ∩ S ⊆ C := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    rintro hmem
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hmem
    exact disjoint_left.mp (hL i).2.2.1 hi hz
  have hCB : C ⊆ B := by
    intro z hz
    by_contra hn
    exact hz.2 (ht ⟨hz.1, hn⟩)
  have hC : IsPreconnected C :=
    MLC.Quadratic.isPreconnected_diff_biUnion hs.isClosed hconn t (L := L) (y := y)
      (fun i _ => (hL i).2.1) (fun i _ => (hL i).2.2.2.1) hc.2
      (fun i _ hi => disjoint_left.mp (hL i).2.2.1 hi hc)
  -- Away from the finitely many attached points, C is already relatively open.
  have local_open (z : C) :
      ∃ V, IsOpen V ∧ z.val ∈ V ∧ V ⊆ B ∧ IsPreconnected (C ∪ (V ∩ S)) := by
    by_cases hx : ∃ i ∈ t, z.val ∈ closure (L i)
    · obtain ⟨i, hi, hz⟩ := hx
      have hf : z.val ∈ frontier (L i) := by
        rw [(hL i).2.1.frontier_eq]
        exact ⟨hz, fun hzi => z.property.2 (mem_iUnion₂.mpr ⟨i, hi, hzi⟩)⟩
      have he : z.val = y i := (hL i).2.2.2.1 ⟨hf, z.property.1⟩
      obtain ⟨V, ho, hy, hv, hvS⟩ := (hL i).2.2.2.2 (he ▸
        (show z.val ∈ B ∩ S from ⟨hCB z.property, z.property.1⟩))
      have hzV : z.val ∈ V := he.symm ▸ hy
      exact ⟨V, ho, hzV, hv, hC.union z.val z.property ⟨hzV, z.property.1⟩ hvS.isPreconnected⟩
    · let V := B \ ⋃ i ∈ t, closure (L i)
      have hsub : V ∩ S ⊆ C := fun w hw => ⟨hw.2, fun hwL => by
        obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwL
        exact hw.1.2 (mem_iUnion₂.mpr ⟨i, hi, subset_closure hwi⟩)⟩
      refine ⟨V, hb.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure),
        ⟨hCB z.property, fun hm => hx (by
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hm
          exact ⟨i, hi, hzi⟩)⟩, sdiff_subset, ?_⟩
      rwa [union_eq_self_of_subset_right hsub]
  choose V hv using local_open
  let U := A ∪ ⋃ z : C, V z
  have hCU : C ⊆ U ∩ S := fun z hz =>
    ⟨Or.inr (mem_iUnion.mpr ⟨⟨z, hz⟩, (hv ⟨z, hz⟩).2.1⟩), hz.1⟩
  refine ⟨U, ha.union (isOpen_iUnion fun z => (hv z).1), subset_union_left,
    union_subset hab (iUnion_subset fun z => (hv z).2.2.1), ⟨⟨c, hCU (hAC hc)⟩, ?_⟩⟩
  apply isPreconnected_of_forall c
  rintro z ⟨hz | hz, hzS⟩
  · exact ⟨C, hCU, hAC hc, hAC ⟨hz, hzS⟩, hC⟩
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hz
    exact ⟨C ∪ (V w ∩ S), union_subset hCU (fun _ h' =>
      ⟨Or.inr (mem_iUnion.mpr ⟨w, h'.1⟩), h'.2⟩), Or.inl (hAC hc), Or.inr ⟨hw, hzS⟩,
      (hv w).2.2.2⟩

namespace Scales

variable (D : Scales c)

theorem domain_open (k : ℕ) : IsOpen (D.domain k) :=
  isOpen_ball.inter (isOpen_ball.preimage (differentiable_phase (D.time k)).continuous)

theorem mem_domain (k : ℕ) : c ∈ D.domain k := by
  refine ⟨mem_ball_self (D.pos k), ?_⟩
  change phase (D.time k) c ∈ ball (phase (D.time k) c) (D.outer k)
  exact mem_ball_self ((D.inner_pos k).trans (D.gap k))

/-- The secant estimate gives a round disk containing the parameter piece.
This suffices to check that a proposed cut misses its protected part. -/
theorem domain_subset_ball (k : ℕ) :
    D.domain k ⊆ ball c (D.outer k / (‖slope c (D.time k)‖ - error c (D.radius k) (D.time k))) := by
  intro z hz
  rw [mem_ball, lt_div_iff₀ (sub_pos.mpr (D.slope_gt k)), mul_comm]
  exact (dist_lower (D.time k) (ball_subset_closedBall hz.1)
    (mem_closedBall_self (D.pos k).le)).trans_lt (mem_ball.mp hz.2)

/-- Enlarging the current parameter domain inside its parameter disk
does not decrease the certified width bound. The next piece may also
be enlarged, since the entire next closed disk maps into the inner mark. -/
theorem width_between {U V : Set ℂ} (k : ℕ) (hu : D.domain k ⊆ U)
    (hv : V ⊆ ball c (D.radius (k+1))) :
    ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤
      extWidth volume (loopFamily (U \ closure V) (closure V) U) := by
  have he := (closure_minimal (hv.trans ball_subset_closedBall) isClosed_closedBall).trans
    (D.next_ball_in_inner k)
  exact (round_le_piece (D.pos k) (D.slope_gt k) (D.inner_pos k) (D.gap k)
    (D.cover k) he).trans (extWidth_mono (loopFamily_mono
      (sdiff_subset_sdiff_left hu) Subset.rfl hu))

/-- Retain a predicate of each chosen piece, for instance its exact
trace in multiplier coordinates. -/
theorem exists_nest_between_with (Q : ℕ → Set ℂ → Prop)
    (h : ∀ k, ∃ U : Set ℂ, IsOpen U ∧ D.domain k ⊆ U ∧ U ⊆ ball c (D.radius k) ∧
      IsConnected (U ∩ S) ∧ Q k U) :
    ∃ N : ConnectedNest S c, ∀ k,
      Q k (N.piece k) ∧ D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball c (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤
        extWidth volume (N.loops k) := by
  choose U hu using h
  have hsub (k : ℕ) : U k ⊆ ball c (D.radius k) := (hu k).2.2.1
  have hnest (k : ℕ) : closure (U (k+1)) ⊆ U k := by
    intro z hz
    have hball : z ∈ closedBall c (D.radius (k+1)) :=
      closure_minimal ((hsub _).trans ball_subset_closedBall) isClosed_closedBall hz
    have hin := D.next_ball_in_inner k hball
    exact (hu k).2.1 ⟨hin.1, closedBall_subset_ball (D.gap k) hin.2⟩
  let N : ConnectedNest S c :=
    { piece := U
      open_piece := fun k => (hu k).1
      contains := fun k => (hu k).2.1 (D.mem_domain k)
      connected := fun k => (hu k).2.2.2.1
      compact_closure := fun k => (isBounded_ball.subset (hsub k)).isCompact_closure
      nested := fun k => subset_closure.trans (hnest k) }
  exact ⟨N, fun k => ⟨(hu k).2.2.2.2, (hu k).2.1, hsub k, hnest k,
    D.width_between k (hu k).2.1 (hsub (k+1))⟩⟩

/-- Choosing any relatively connected enlargement within each parameter
disk preserves strict nesting and the same lower bound for the width. -/
theorem exists_nest_between
    (h : ∀ k, ∃ U : Set ℂ, IsOpen U ∧ D.domain k ⊆ U ∧ U ⊆ ball c (D.radius k) ∧
      IsConnected (U ∩ S)) :
    ∃ N : ConnectedNest S c, ∀ k,
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball c (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤
        extWidth volume (N.loops k) := by
  obtain ⟨N, hn⟩ := D.exists_nest_between_with (S := S) (fun _ _ => True) (fun k => by
    obtain ⟨U, ho, hd, hb, hc⟩ := h k
    exact ⟨U, ho, hd, hb, hc, trivial⟩)
  exact ⟨N, fun k => (hn k).2⟩

/-- Pointwise separating cuts at the chosen radii yield an actual nest and
the per-level bound. There is no connectivity or shrinking hypothesis at c. -/
theorem exists_nest_of_cuts (hs : IsCompact S) (hconn : IsPreconnected S) (hc : c ∈ S)
    (hcut : ∀ k, SeparatingCuts S (D.domain k) (ball c (D.radius k))) :
    ∃ N : ConnectedNest S c, ∀ k,
      D.domain k ⊆ N.piece k ∧ N.piece k ⊆ ball c (D.radius k) ∧
      closure (N.piece (k+1)) ⊆ N.piece k ∧
      ENNReal.ofReal (Real.log (D.outer k / D.inner k) / (2 * Real.pi)) ≤
        extWidth volume (N.loops k) := by
  apply D.exists_nest_between
  intro k
  exact (hcut k).exists_open_between hs hconn (D.domain_open k) isOpen_ball
    inter_subset_left ⟨D.mem_domain k, hc⟩

/-- The marked level comparison, with one common nest for all the levels. -/
theorem comparison_of_cuts {K O : ℕ → Set ℂ}
    (T : ∀ k, Qc.OpenRoundAnnulusChart (K k) (O k))
    (hs : IsCompact S) (hconn : IsPreconnected S) (hc : c ∈ S)
    (hcut : ∀ k, SeparatingCuts S (D.domain k) (ball c (D.radius k)))
    (hsize : ∀ k, (T k).R / (T k).r ≤ D.outer k / D.inner k) :
    ∃ N : ConnectedNest S c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      extWidth volume (loopFamily (O k \ K k) (K k) (O k)) ≤ extWidth volume (N.loops k) := by
  obtain ⟨N, hn⟩ := D.exists_nest_of_cuts hs hconn hc hcut
  exact ⟨N, fun k => ⟨(hn k).2.2.1, D.chart_le_of_bound k (hn k).2.2.2 (T k) (hsize k)⟩⟩

end Scales

end MLC.Foundations.Form.PhaseDisk
