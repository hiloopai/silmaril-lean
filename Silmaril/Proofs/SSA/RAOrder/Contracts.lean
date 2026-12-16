module

public import Silmaril.SSA.RAOrder.Defs
import Silmaril.Proofs.SSA.RAOrder.Frames
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms
import Silmaril.SSA.RAMovingFrame.Thms

/-! Characteristic separation triples on Neel Krishnaswami's RA machine.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Proofs
open Nom SepAlg Machine RA
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {c d : Tree (raSig A V).R X} {h g w : WStore A V} {D : Finset A}

theorem exitPost_supported (sd : Supports (↑D : Set A) d) (sh : supp h ⊆ D) :
    Supports (↑D : Set A) (exitPost D d h) := by
  apply supports_set
  rintro π fix ⟨x, k⟩ ⟨B, dis, e⟩
  have e' := e.smul raW_equivariant π
  rw [sd π fix, supp_supports h π (fun a ha => fix a (sh ha))] at e'
  exact ⟨_, disjoint_map_of_fixes fix dis, e'⟩

theorem exitPost_triple (sd : Supports (↑D : Set A) d) (sh : supp h ⊆ D)
    (safe : ¬ (raW A V).Faults d h) : (raW A V).Triple d {h} (exitPost D d h) := by
  rintro h rfl g w j
  refine ⟨raW_persInv.not_faults ⟨acts_true _, safe⟩ j, ?_⟩
  intro _ _ _ run
  obtain ⟨B, x, u, e, eq⟩ := run.exitsD raW_equivariant (supp g ∪ D)
  obtain ⟨k, l, jk, jl, el⟩ := raW_localInv.exitsD_move e ⟨acts_true _, safe⟩ j (join_emp h)
    (by rw [NomSepAlg.supp_emp]; simp)
  rw [join_func jl (join_emp k)] at el
  have dis := e.disjoint.mono_right Finset.subset_union_right
  exact ⟨B, x, k, u, eq, e.disjoint.mono_right Finset.subset_union_left,
    ⟨D, exitPost_supported sd sh, dis⟩, jk, B, dis, el.exits⟩

/-- On a fresh representative, the names outside the vocabulary are exactly
the private names that occur. This recovers restriction from an ordinary post. -/
private theorem private_iff {B : Finset A} {x : X} {k : WStore A V}
    (sd : Supports (↑D : Set A) d) (sh : supp h ⊆ D)
    (e : (raW A V).Exits d h B x k) (dis : Disjoint B D)
    {a : A} (ha : a ∈ supp (x, k)) : a ∈ B ↔ a ∉ D := by
  refine ⟨fun hb => Finset.disjoint_left.mp dis hb, fun hn => ?_⟩
  have bound := e.supp_subset_union raW_noInvent sd ha
  exact (Finset.mem_union.mp bound).resolve_left
    (fun hav => hn (Finset.union_subset le_rfl sh hav))

private theorem preserves_of_refAt (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (r : (raW A V).RefAt c d h) (Q : Set (X × WStore A V)) : Preserves c d h Q := by
  by_cases bad : (raW A V).Faults d h
  · have no : ¬ (raW A V).Triple d {h} Q := fun t => (t h rfl _ _ (join_emp h)).1 bad
    exact ⟨fun t => (no t).elim, fun t => (no t.1).elim⟩
  have f := (refines_iff_refAt sc sd bad).mpr r
  exact ⟨f.triple, Silmaril.SSA.RAMovingFrame.refines_total f⟩

theorem refAt_iff_exitPost (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (sh : supp h ⊆ D) : (raW A V).RefAt c d h ↔ Preserves c d h (exitPost D d h) := by
  refine ⟨fun r => preserves_of_refAt ⟨D, sc⟩ ⟨D, sd⟩ r _, fun keep => ?_⟩
  by_cases bad : (raW A V).Faults d h
  · exact .inl bad
  have spec := exitPost_triple sd sh bad
  have impl := keep.1 spec
  refine .inr ⟨(impl h rfl _ _ (join_emp h)).1, ?_, ?_⟩
  · rintro _ ⟨_, _, _, run, rfl⟩
    obtain ⟨B, x, k, e, eq⟩ := run.exitsD raW_equivariant D
    obtain ⟨m, j, post⟩ := impl.exits (exitPost_supported sd sh) rfl (join_emp h) e.exits
      (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact e.disjoint)
    rw [join_cancel j (join_emp k)] at post
    obtain ⟨C, dis, ed⟩ := post
    exact ⟨C, x, k, ed, eq.trans (Res.mk_congr fun a ha =>
      (private_iff sc sh e.exits e.disjoint ha).trans (private_iff sd sh ed dis ha).symm)⟩
  · intro dv
    by_contra nd
    have total : (raW A V).TripleTotal d {h} (exitPost D d h) := by
      refine ⟨spec, ?_⟩
      rintro h rfl g w j
      refine ⟨fun v => nd ((diverges_frame_iff ⟨D, sd⟩ bad j).mp v), ?_⟩
      rintro ⟨_, _, a, _, _, _, blocked⟩
      exact raW_not_blocked a _ blocked
    exact ((keep.2 total).2 h rfl _ _ (join_emp h)).1 dv

theorem refAt_iff_contracts (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d) :
    (raW A V).RefAt c d h ↔ Contracts c d h := by
  refine ⟨fun r _ Q _ => preserves_of_refAt sc sd r Q, fun keep => ?_⟩
  obtain ⟨s, hs⟩ := sc
  obtain ⟨t, ht⟩ := sd
  let D := s ∪ t ∪ supp h
  have cs : Supports (↑D : Set A) c :=
    hs.mono (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left))
  have ds : Supports (↑D : Set A) d :=
    ht.mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))
  have sh : supp h ⊆ D := Finset.subset_union_right
  exact (refAt_iff_exitPost cs ds sh).mpr (keep D _ (exitPost_supported ds sh))

theorem refines_frame (r : (raW A V).Refines c d {h}) (j : Join h g w) :
    (raW A V).Refines c d {w} := by
  rintro w rfl u z j'
  obtain ⟨_, _, jz⟩ := join_assoc j j'
  exact r _ rfl _ _ jz

theorem greatest (R : Tree (raSig A V).R X → Tree (raSig A V).R X → WStore A V → Prop)
    (frame : ∀ c d h g w, R c d h → Join h g w → R c d w) :
    (∀ c d h, Tree.FinSupp A c → Tree.FinSupp A d → R c d h → Contracts c d h) ↔
    (∀ c d h, Tree.FinSupp A c → Tree.FinSupp A d → R c d h → (raW A V).Refines c d {h}) := by
  constructor
  · rintro obs c d h sc sd r h rfl g w j
    exact (refAt_iff_contracts sc sd).mpr (obs c d w sc sd (frame c d h g w r j))
  · intro sub c d h sc sd r
    exact (refAt_iff_contracts sc sd).mp (sub c d h sc sd r h rfl _ _ (join_emp h))

end SSA.RAOrder.Proofs
