import Mlc.Foundations.FQcPhaseCuts

/-!
# Joint separation by disk coordinates

Use every affine half-plane in each coordinate. This lets several disks
isolate a point even when every individual coordinate has a large fibre.
-/

open Set Metric Topology Filter MeasureTheory MLC.Research

namespace MLC.Foundations.Form.PhaseDisk

/-- A continuous disk coordinate, locally constant off its parameter disk. -/
structure DiskCoordinate (S : Set ℂ) where
  param : ↥(closedBall (0 : ℂ) 1) → S
  coord : S → ℂ
  param_cont : Continuous param
  coord_cont : Continuous coord
  inverse : ∀ z, coord (param z) = z
  off : ∀ x, x ∉ range param → ∀ᶠ y in 𝓝 x, coord y = coord x

namespace DiskCoordinate

variable {S : Set ℂ} {c : S} {ι : Type*}

/-- A different disk that touches this one at most once is collapsed
by this coordinate. -/
theorem constant_on (D E : DiskCoordinate S)
    (h : (range E.param ∩ range D.param).Subsingleton)
    (x y : ↥(closedBall (0 : ℂ) 1)) : D.coord (E.param x) = D.coord (E.param y) := by
  have hconn : IsPreconnected (range E.param) := by
    have hu : IsPreconnected (univ : Set ↥(closedBall (0 : ℂ) 1)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_val]
      exact (convex_closedBall _ _).isPreconnected
    rw [← image_univ]
    exact hu.image _ E.param_cont.continuousOn
  have aux (l : ℂ →L[ℝ] ℝ) : l (D.coord (E.param x)) = l (D.coord (E.param y)) :=
    CompatibleLevels.eq_of_single_contact hconn h (l.continuous.comp D.coord_cont)
      (fun a ha => (D.off a ha).mono fun b hb => congrArg l hb) ⟨x, rfl⟩ ⟨y, rfl⟩
  exact Complex.ext (aux Complex.reCLM) (aux Complex.imCLM)

private theorem linear_separation {x y : ℂ} (hne : x ≠ y) :
    ∃ l : ℂ →L[ℝ] ℝ, l x < l y := by
  by_contra! h
  have eq (l : ℂ →L[ℝ] ℝ) : l x = l y := le_antisymm
    (by simpa using h (-l)) (h l)
  exact hne (Complex.ext (eq Complex.reCLM) (eq Complex.imCLM))

/-- Joint separation suffices. Each coordinate may have a nontrivial
fibre at the centre. No bound on the number of disks is needed. -/
theorem comparison (D : ι → DiskCoordinate S)
    (ht : ∀ i j, i ≠ j → (range (D i).param ∩ range (D j).param).Subsingleton)
    (hs : IsCompact S) (hp : IsPreconnected S)
    (hsep : ∀ x : S, (∀ i, (D i).coord x = (D i).coord c) → x = c)
    (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∃ N : ConnectedNest S c, ∀ k, closure (N.piece (k+1)) ⊆ N.piece k ∧
      (ENNReal.ofReal (w k))⁻¹ ≤ extWidth volume (N.loops k) := by
  let I := ι × (ℂ →L[ℝ] ℝ) × ℝ
  let h (i : I) (x : S) := i.2.1 ((D i.1).coord x) - i.2.2
  have H : CompatibleLevels h := by
    refine CompatibleLevels.of_touching_disks
      (fun i => (i.2.1.continuous.comp (D i.1).coord_cont).sub continuous_const)
      (fun i => (D i.1).param) (fun i => (D i.1).param_cont)
      (fun i x hx => ((D i.1).off x hx).mono fun y hy => by unfold h; rw [hy])
      ?_ (fun i z => i.2.1 z - i.2.2) ?_ ?_ ?_
    · intro i j
      by_cases hij : i.1 = j.1
      · exact Or.inl (by rw [hij])
      · exact Or.inr (ht _ _ hij)
    · intro i z
      unfold h
      rw [(D i.1).inverse]
    · intro i a
      simp only [sub_eq_iff_eq_add]
      exact convex_hyperplane i.2.1.toLinearMap.isLinear _
    · intro i a
      simp only [le_sub_iff_add_le]
      exact convex_halfSpace_ge i.2.1.toLinearMap.isLinear _
  have sep (x : S) (hx : x ≠ c) : ∃ i, h i x < 0 ∧ 0 < h i c := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hsep x) hx)
    obtain ⟨l, hl⟩ := linear_separation hi
    obtain ⟨t, hl, hu⟩ := exists_between hl
    exact ⟨(i, l, t), sub_neg.mpr hl, sub_pos.mpr hu⟩
  obtain ⟨time, _, ht'⟩ := exists_regular_times c
  obtain ⟨_, N, _, hn⟩ := H.comparison_at hs hp sep time (fun k => (ht' k).2.2) w hw
  exact ⟨N, fun k => (hn k).2.2⟩

end DiskCoordinate

end MLC.Foundations.Form.PhaseDisk
