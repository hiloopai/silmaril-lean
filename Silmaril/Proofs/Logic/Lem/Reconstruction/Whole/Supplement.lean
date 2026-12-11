module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Proofs
open Elaboration
variable {t : Surface.Target} {r : Rules}

theorem nominal (g : Datatype.Adapter.Prepared) (want : Key → Bool) :
    PreservesHeaders r ((Recursion.Nominal.Mutual.Written.rules g r.target want).union r rfl) := by
  rintro _ _ d _ _ form ((no | direct) | ⟨cs, step | std⟩)
  · exact no.elim
  · exact .inl direct
  · obtain ⟨x, _⟩ := step
    obtain ⟨_, eq, _⟩ := x.site
    simp [eq, header] at form
  · exact .inr ⟨cs, std⟩

theorem mapped (level : String → Nat) :
    PreservesHeaders r ((Indreln.Source.Mapped.policy r.target level).union r rfl) := by
  rintro _ _ d _ _ form ((nested | direct) | ⟨cs, no | std⟩)
  · obtain ⟨_, _, _, _, _, _, _, eq, _⟩ := nested
    simp [eq, header] at form
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

theorem alloc_header {d : Surface.Decl} {pub} (h : allocation d pub) : header d.val := by
  rcases h with ⟨_, eq⟩ | h
  · simp [eq, header]
  · unfold Numeric.Source.Whole.site at h; split at h <;> simp_all [header]

open Library.Lists in
theorem unfoldr (r : Rules) : PreservesAllocations r ((Unfoldr.rules r.target).union r rfl) := by
  rintro _ s d _ _ form ((guard | direct) | ⟨cs, no | std⟩)
  · have h := alloc_header form
    have ok := guard.2.1
    unfold header at h
    split at h <;> simp_all [Unfoldr.accepts, Unfoldr.selected]
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

open Library.Collections in
theorem ordered (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary) :
    PreservesAllocations p.rules (Ordered.policy p arb) := by
  rintro _ _ d _ _ form ((coll | direct) | ⟨cs, no | std⟩)
  · cases coll with
    | op _ _ _ _ _ _ src _ _ =>
      unfold allocation Numeric.Source.Whole.site at form
      generalize d.val = node at src form
      cases src
      simp [Op.publication] at form
    | printer => cases ‹Surface.TermRep› <;> simp [allocation, Numeric.Source.Whole.site, Library.Lists.publication] at form
    | _ => simp [allocation, Numeric.Source.Whole.site] at form
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

variable (a : Standard.Prepared t) (back : PreservesAllocations a.rules r) {w : World} {s : Scope} {p : Publication}

include back in
theorem numeric {d} (hr : w.rules = some r) (i : CheckedInstallation w s d p)
    (h : Numeric.Source.Whole.site d p) : Numeric.Source.Whole.Ready t a.types i.extension s d p := by
  exact Numeric.Source.Whole.of_standard a i.extension
    (back _ _ _ _ _ (.inr h) (Datatype.Source.Whole.rule hr i.justified)) h

include back in
theorem datatype {l ds} (hr : w.rules = some r) (i : CheckedInstallation w s ⟨l, .types ds⟩ p)
    (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    ∃ x : Installation (Datatypes.contract a.groups) i.extension s ⟨l, .types ds⟩ p, Datatypes.law a.groups x := by
  refine Datatypes.certificate _ (a.datatypeDecl
    (back _ _ _ _ _ (.inl ⟨ds, rfl⟩) (Datatype.Source.Whole.rule hr i.justified)) ?_ (fun h => (path.2 h).elim))
  intro x c _ h
  cases h with | intro eq => exact path.1 eq

include back in
theorem inductive_group {l ds} (hr : w.rules = some r) (i : CheckedInstallation w s ⟨l, .types ds⟩ p)
    (form : Datatype.Source.Whole.hasInductive (.install s ⟨l, .types ds⟩ p)) :
    ∃ x : Installation (Datatypes.contract a.groups) i.extension s ⟨l, .types ds⟩ p, Datatypes.law a.groups x := by
  have has : Datatype.Source.inductives ds ≠ [] := fun bad => by
    simp [Datatype.Source.Whole.hasInductive, bad] at form
  refine Datatypes.certificate _ (a.datatypeDecl
    (back _ _ _ _ _ (.inl ⟨ds, rfl⟩) (Datatype.Source.Whole.rule hr i.justified)) ?_ ?_)
  · intro x c eq hk; cases hk; subst ds; exact has rfl
  · intro _ x eq; subst ds; unfold Library.Word.opaque?; split <;> first | rfl | exact (has rfl).elim

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Proofs
