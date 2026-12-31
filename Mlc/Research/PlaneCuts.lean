import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Removing finitely many open sets attached at a point

These two lemmas are extracted unchanged from `Mlc.Research.PlaneRegions`.
They are also used for choosing parameter neighbourhoods at a fixed scale.
-/

open Set Topology

namespace MLC.Quadratic

/-- Removing from a connected closed set an open set with at most one frontier point in it. -/
theorem isPreconnected_diff_of_frontier {X L : Set ℂ} (hX : IsClosed X) (hXc : IsPreconnected X) (hL : IsOpen L) {y p : ℂ}
    (hfr : frontier L ∩ X ⊆ {y}) (hp : p ∈ X) (hpL : p ∉ L) : IsPreconnected (X \ L) := by
  by_cases hy : y ∈ frontier L ∩ X
  · have hyL : y ∉ L := fun h => by have := hy.1; rw [hL.frontier_eq] at this; exact this.2 h
    have hXL : IsClosed (X \ L) := hX.sdiff hL
    have hcl : IsClosed (X ∩ closure L) := hX.inter isClosed_closure
    rw [isPreconnected_closed_iff]
    have key : ∀ u v : Set ℂ, IsClosed u → IsClosed v → X \ L ⊆ u ∪ v → y ∈ u → (X \ L ∩ v).Nonempty →
        (X \ L ∩ (u ∩ v)).Nonempty := by
      intro u v hu hv hcov hyu hne
      obtain ⟨b, hb, hbv⟩ := hne
      have h1 := isPreconnected_closed_iff.1 hXc ((X \ L ∩ u) ∪ (X ∩ closure L)) (X \ L ∩ v)
        ((hXL.inter hu).union hcl) (hXL.inter hv) (fun x hx => by
          by_cases hxL : x ∈ L
          · exact Or.inl (Or.inr ⟨hx, subset_closure hxL⟩)
          · rcases hcov ⟨hx, hxL⟩ with h | h
            · exact Or.inl (Or.inl ⟨⟨hx, hxL⟩, h⟩)
            · exact Or.inr ⟨⟨hx, hxL⟩, h⟩)
        ⟨y, hy.2, Or.inl ⟨⟨hy.2, hyL⟩, hyu⟩⟩ ⟨b, hb.1, hb, hbv⟩
      obtain ⟨x, hxX, h2, h3⟩ := h1
      rcases h2 with h2 | h2
      · exact ⟨x, h2.1, h2.2, h3.2⟩
      · have : x = y := hfr ⟨by rw [hL.frontier_eq]; exact ⟨h2.2, h3.1.2⟩, hxX⟩
        exact ⟨x, h3.1, this ▸ hyu, h3.2⟩
    intro u v hu hv hcov hne hne'
    rcases hcov ⟨hy.2, hyL⟩ with h | h
    · exact key u v hu hv hcov h hne'
    · rw [inter_comm u v]
      exact key v u hv hu (by rwa [union_comm]) h hne
  · -- `X` misses the frontier, so it misses `L`
    have h0 : frontier L ∩ X = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hy (by
      have : x = y := hfr hx
      exact this ▸ hx)
    have hXL : X ∩ L = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨w, hw, h1, h2⟩ := hXc L (closure L)ᶜ hL isClosed_closure.isOpen_compl (fun w hw => by
          by_cases h : w ∈ closure L
          · left
            by_contra hwL
            have : w ∈ frontier L ∩ X := ⟨by rw [hL.frontier_eq]; exact ⟨h, hwL⟩, hw⟩
            rw [h0] at this; exact this
          · exact Or.inr h) ⟨x, hx⟩ ⟨p, hp, fun h => by
            have : p ∈ frontier L ∩ X := ⟨by rw [hL.frontier_eq]; exact ⟨h, hpL⟩, hp⟩
            rw [h0] at this; exact this⟩
      exact h2 (subset_closure h1)
    rwa [show X \ L = X by ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun hL => by
      have : x ∈ X ∩ L := ⟨h, hL⟩
      rw [hXL] at this; exact this⟩⟩]

/-- The same for finitely many open sets. -/
theorem isPreconnected_diff_biUnion {ι : Type*} {X : Set ℂ} (hX : IsClosed X) (hXc : IsPreconnected X) (S : Finset ι) {L : ι → Set ℂ}
    {y : ι → ℂ} (hL : ∀ i ∈ S, IsOpen (L i)) (hfr : ∀ i ∈ S, frontier (L i) ∩ X ⊆ {y i}) {p : ℂ} (hp : p ∈ X) (hpL : ∀ i ∈ S, p ∉ L i) :
    IsPreconnected (X \ ⋃ i ∈ S, L i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hXc
  | insert i S hi ih =>
    have h1 := ih (fun j hj => hL j (Finset.mem_insert_of_mem hj)) (fun j hj => hfr j (Finset.mem_insert_of_mem hj))
      fun j hj => hpL j (Finset.mem_insert_of_mem hj)
    have hcl : IsClosed (X \ ⋃ j ∈ S, L j) :=
      hX.sdiff (isOpen_biUnion fun j hj => hL j (Finset.mem_insert_of_mem hj))
    have h2 := isPreconnected_diff_of_frontier hcl h1 (hL i (Finset.mem_insert_self i S)) (y := y i) (p := p)
      (fun x hx => hfr i (Finset.mem_insert_self i S) ⟨hx.1, hx.2.1⟩)
      ⟨hp, by simp only [mem_iUnion, not_exists]; exact fun j hj => hpL j (Finset.mem_insert_of_mem hj)⟩
      (hpL i (Finset.mem_insert_self i S))
    have e : X \ ⋃ j ∈ insert i S, L j = (X \ ⋃ j ∈ S, L j) \ L i := by
      rw [Finset.set_biUnion_insert, union_comm, Set.sdiff_sdiff]
    rw [e]; exact h2

end MLC.Quadratic
