import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Finite.Lattice

/-!
# Cutting a connected space along level sets

The trace of a cut can be an arc. After any earlier cuts the surviving
frontier must still be covered by a preconnected subset on the retained
side. The disk criterion checks this by convexity in the coordinates of
each individual cut. Different cuts can use different disks.
-/

open Set Metric Topology Filter

namespace MLC.Foundations.Form.PhaseDisk

variable {X ι : Type*} [TopologicalSpace X]

/-- The portion of the frontier in the old piece can be joined inside
the retained piece. Empty frontier traces are allowed. -/
theorem preconnected_sdiff_of_trace {Y L C : Set X} (hy : IsClosed Y)
    (hc : IsPreconnected Y) (ho : IsOpen L) (hC : IsPreconnected C)
    (hsub : C ⊆ Y \ L) (hf : frontier L ∩ Y ⊆ C) : IsPreconnected (Y \ L) := by
  have key (u v : Set X) (hu : IsClosed u) (hv : IsClosed v) (huv : Y \ L ⊆ u ∪ v)
      (hne : (Y \ L ∩ u).Nonempty) (hne' : (Y \ L ∩ v).Nonempty) (hCu : C ⊆ u) :
      (Y \ L ∩ (u ∩ v)).Nonempty := by
    obtain ⟨x, hx, hxu⟩ := hne
    obtain ⟨y, hy', hyv⟩ := hne'
    obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.mp hc
      (u ∪ closure L) (Y \ L ∩ v) (hu.union isClosed_closure) ((hy.sdiff ho).inter hv)
      (fun w hw => by
        by_cases h : w ∈ L
        · exact Or.inl (Or.inr (subset_closure h))
        · rcases huv ⟨hw, h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨⟨hw, h⟩, h'⟩)
      ⟨x, hx.1, Or.inl hxu⟩ ⟨y, hy'.1, hy', hyv⟩
    refine ⟨z, hzv.1, ?_, hzv.2⟩
    rcases hzu with h | h
    · exact h
    · exact hCu (hf ⟨by rw [ho.frontier_eq]; exact ⟨h, hzv.1.2⟩, hz⟩)
  rw [isPreconnected_closed_iff]
  intro u v hu hv huv hne hne'
  by_cases hCu : C ⊆ u
  · exact key u v hu hv huv hne hne' hCu
  by_cases hCv : C ⊆ v
  · rw [inter_comm u v]
    exact key v u hv hu (by rwa [union_comm]) hne' hne hCv
  obtain ⟨x, hx, hxu⟩ := not_subset.mp hCu
  obtain ⟨y, hy', hyv⟩ := not_subset.mp hCv
  exact (isPreconnected_closed_iff.mp hC u v hu hv (hsub.trans huv)
    ⟨y, hy', (huv (hsub hy')).resolve_right hyv⟩
    ⟨x, hx, (huv (hsub hx)).resolve_left hxu⟩).mono (inter_subset_inter hsub Subset.rfl)

/-- Closed sides retained in a finite set of cuts. -/
def retained (h : ι → X → ℝ) (s : Finset ι) (t : ι → ℝ) : Set X :=
  {x | ∀ i ∈ s, t i ≤ h i x}

/-- All cuts are taken relative to X. The preconnected set C may
depend on the preceding closed constraints. -/
structure CompatibleLevels (h : ι → X → ℝ) : Prop where
  cont : ∀ i, Continuous (h i)
  trace : ∀ (i : ι) (a : ℝ) (s : Finset ι) (t : ι → ℝ), ∃ C : Set X,
    IsPreconnected C ∧ C ⊆ retained h s t \ {x | h i x < a} ∧
      frontier {x | h i x < a} ∩ retained h s t ⊆ C

namespace CompatibleLevels

variable {h : ι → X → ℝ}

/-- Removing the open sides preserves preconnectedness at every finite step. -/
theorem closed_sides (H : CompatibleLevels h) (hx : IsPreconnected (univ : Set X))
    (s : Finset ι) (t : ι → ℝ) :
    IsClosed (retained h s t) ∧ IsPreconnected (retained h s t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [retained] using And.intro (show IsClosed (univ : Set X) from isClosed_univ) hx
  | @insert i s _ ih =>
    have he : retained h (insert i s) t = retained h s t \ {x | h i x < t i} := by
      ext x
      simp [retained, and_comm]
    rw [he]
    have ho : IsOpen {x | h i x < t i} := isOpen_lt (H.cont i) continuous_const
    obtain ⟨C, hC, hsub, hf⟩ := H.trace i (t i) s t
    exact ⟨ih.1.sdiff ho, preconnected_sdiff_of_trace ih.1 ih.2 ho hC hsub hf⟩

/-- Move the cuts inward just far enough to keep a given pair of points.
This opens all the sides simultaneously, including at chord endpoints. -/
theorem open_sides (H : CompatibleLevels h) (hx : IsPreconnected (univ : Set X))
    (s : Finset ι) (t : ι → ℝ) :
    IsOpen {x | ∀ i ∈ s, t i < h i x} ∧ IsPreconnected {x | ∀ i ∈ s, t i < h i x} := by
  constructor
  · have he : {x | ∀ i ∈ s, t i < h i x} = ⋂ i ∈ s, {x | t i < h i x} := by
      ext; simp
    rw [he]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (H.cont i)
  · apply isPreconnected_of_forall_pair
    intro x hx' y hy
    let u (i : ι) := min (h i x) (h i y)
    exact ⟨retained h s u, fun z hz i hi => (lt_min (hx' i hi) (hy i hi)).trans_le (hz i hi),
      fun _ _ => min_le_left _ _, fun _ _ => min_le_right _ _, (H.closed_sides hx s u).2⟩

/-- In disk i the boundary of every cut i lies on a convex level set.
Every other retained side cuts out a convex set in these coordinates.
Local constancy away from disk i excludes additional frontier points. -/
theorem of_disks (hc : ∀ i, Continuous (h i))
    (p : ι → ↥(closedBall (0 : ℂ) 1) → X) (hp : ∀ i, Continuous (p i))
    (hloc : ∀ i x, x ∉ range (p i) → ∀ᶠ y in 𝓝 x, h i y = h i x)
    (v : ι → ι → ℂ → ℝ) (hv : ∀ i j z, h j (p i z) = v i j z)
    (hline : ∀ i a, Convex ℝ {z | v i i z = a})
    (hside : ∀ i j b, Convex ℝ {z | b ≤ v i j z}) : CompatibleLevels h := by
  refine ⟨hc, fun i a s t => ?_⟩
  let K : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ v i i z = a ∧ ∀ j ∈ s, t j ≤ v i j z}
  have hK : Convex ℝ K := by
    intro x hx y hy u w hu hw huw
    exact ⟨convex_closedBall _ _ hx.1 hy.1 hu hw huw,
      hline i a hx.2.1 hy.2.1 hu hw huw,
      fun j hj => hside i j (t j) (hx.2.2 j hj) (hy.2.2 j hj) hu hw huw⟩
  let V : Set ↥(closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' K
  have hV : IsPreconnected V := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have e : Subtype.val '' V = K :=
      Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz)
        (fun z hz => ⟨⟨z, hz.1⟩, hz, rfl⟩)
    rw [e]
    exact hK.isPreconnected
  refine ⟨p i '' V, hV.image _ (hp i).continuousOn, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change (z : ℂ) ∈ K at hz
    exact ⟨fun j hj => (hv i j z).symm ▸ hz.2.2 j hj,
      (show ¬ h i (p i z) < a by rw [hv, hz.2.1]; exact lt_irrefl _)⟩
  · rintro x ⟨hx, hxt⟩
    have he : h i x = a := frontier_lt_subset_eq (hc i) continuous_const hx
    have hr : x ∈ range (p i) := by
      by_contra hn
      have hm : ∀ᶠ y in 𝓝 x, h i y = a := (hloc i x hn).mono fun y hy => hy.trans he
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hx.1 _ hm
      exact (ne_of_lt (show h i z < a from hz')) hz
    obtain ⟨z, rfl⟩ := hr
    exact ⟨z, ⟨z.property, (hv i i z).symm.trans he, fun j hj =>
      (hxt j hj).trans_eq (hv i j z)⟩, rfl⟩

/-- If Y meets the exceptional set in at most one point, a continuous
coordinate locally constant off that set is constant on Y. A fibre
missing the exceptional set is relatively open as well as closed. -/
theorem eq_of_single_contact {Y E : Set X} (hy : IsPreconnected Y)
    (he : (Y ∩ E).Subsingleton) {f : X → ℝ} (hf : Continuous f)
    (hloc : ∀ x, x ∉ E → ∀ᶠ y in 𝓝 x, f y = f x) {u v : X} (hu : u ∈ Y) (hv : v ∈ Y) :
    f u = f v := by
  have key (a : X) (ha : a ∈ Y) (hne : ∀ z ∈ Y ∩ E, f z ≠ f a) :
      ∀ b ∈ Y, f b = f a := by
    let F := {x | f x = f a}
    have hF : IsClosed F := isClosed_eq hf continuous_const
    have hopen (x) (hx : x ∈ Y) (heq : f x = f a) : x ∈ interior F := by
      apply mem_interior_iff_mem_nhds.mpr
      exact (hloc x (fun h => hne x ⟨hx, h⟩ heq)).mono fun _ h => h.trans heq
    have sub : Y ⊆ interior F := hy.subset_of_closure_inter_subset isOpen_interior
      ⟨a, ha, hopen a ha rfl⟩ (fun x hx =>
        hopen x hx.2 (closure_minimal interior_subset hF hx.1))
    exact fun b hb => interior_subset (sub hb)
  by_cases hx : ∃ z ∈ Y ∩ E, f z = f u
  · obtain ⟨z, hz, hzu⟩ := hx
    by_contra hne
    exact hne (key v hv (fun w hw hwv => hne
      (hzu.symm.trans ((congrArg f (he hz hw)).trans hwv))) u hu)
  · exact (key u hu (fun z hz e => hx ⟨z, hz, e⟩) v hv).symm

/-- Disks may carry many different chord directions. Distinct disks
meeting in at most one point impose only constant constraints on one
another. No transition functions between different disks are needed. -/
theorem of_touching_disks (hc : ∀ i, Continuous (h i))
    (p : ι → ↥(closedBall (0 : ℂ) 1) → X) (hp : ∀ i, Continuous (p i))
    (hloc : ∀ i x, x ∉ range (p i) → ∀ᶠ y in 𝓝 x, h i y = h i x)
    (htouch : ∀ i j, p i = p j ∨ (range (p i) ∩ range (p j)).Subsingleton)
    (v : ι → ℂ → ℝ) (hv : ∀ i z, h i (p i z) = v i z)
    (hline : ∀ i a, Convex ℝ {z | v i z = a})
    (hside : ∀ i b, Convex ℝ {z | b ≤ v i z}) : CompatibleLevels h := by
  classical
  let o : ↥(closedBall (0 : ℂ) 1) := ⟨0, mem_closedBall_self zero_le_one⟩
  have hconn (i) : IsPreconnected (range (p i)) := by
    have hx : IsPreconnected (univ : Set ↥(closedBall (0 : ℂ) 1)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_val]
      exact (convex_closedBall _ _).isPreconnected
    rw [← image_univ]
    exact hx.image _ (hp i).continuousOn
  let w (i j : ι) (z : ℂ) := if p i = p j then v j z else h j (p i o)
  refine of_disks hc p hp hloc w ?_ ?_ ?_
  · intro i j z
    unfold w
    split_ifs with hij
    · rw [hij, hv]
    · exact eq_of_single_contact (hconn i) ((htouch i j).resolve_left hij) (hc j)
        (hloc j) ⟨z, rfl⟩ ⟨o, rfl⟩
  · intro i a
    simpa only [w, ite_true] using hline i a
  · intro i j b
    by_cases hij : p i = p j
    · simp only [w, ite_eq_left hij]
      exact hside j b
    · simp only [w, ite_eq_right hij]
      exact fun _ hx _ _ _ _ _ _ _ => hx

end CompatibleLevels

end MLC.Foundations.Form.PhaseDisk
