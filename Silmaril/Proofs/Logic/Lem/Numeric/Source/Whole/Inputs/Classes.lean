module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Classes.Defs

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
open Elaboration (World Extension Scope Publication)
open Reconstruction.Whole (Installation Plan)
open Standard.Denotation.Whole (inputLaw)
open Development (pinned)
variable {t : Surface.Target} {T : Core.TypeModel} {w v : World}
  {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

variable {k : Plan d} {r : Elaboration.Rules} {inc : Elaboration.Component (Classes.Adapter.rules t) r T}
  {L : Classes.Reconstruction.Whole.Profile r T}

private theorem ordinary_publication {rhs k n ps info} (h : Classes.Adapter.Destination w s info d.val rhs ps k p n) :
    p.families = [] := by
  cases h <;> rfl

theorem disjoint_classes (h : contract t T f s d p k) :
    ¬ Reconstruction.Whole.Contract.union (Classes.Reconstruction.Declarations.contract inc)
      (Classes.Reconstruction.Whole.contractWith inc L) f s d p k := by
  obtain ⟨law, h⟩ := h
  rintro (cls | ⟨x, b, _⟩)
  · have tag := Classes.Reconstruction.Declarations.declaration_kind cls
    cases h <;> cases tag
  · have spec := x.written
    have pub := ordinary_publication x.destination
    cases h with
    | spec => cases spec
    | binding | representation => cases pub

open Classes.Reconstruction.Declarations (class_input_iff)
variable (a : Standard.Prepared t)

theorem both (i : Installation (WithClasses.contract a) f s d p) :
    inputLaw pinned (WithClasses.interpretation a) i ↔ WithClasses.law a i := by
  apply Iff.trans (Standard.Denotation.Whole.union_iff _)
  constructor
  · rintro ⟨l, r⟩
    rcases i.authorized with u | v
    · exact .inl ⟨⟨_, u, _⟩, rfl, (pinned_iff _).mp (l u)⟩
    · exact .inr ⟨⟨_, v, _⟩, rfl, (class_input_iff pinned _).mp (r v)⟩
  · rintro (⟨j, rfl, h⟩ | ⟨j, rfl, h⟩)
    · exact ⟨fun _ => h.input, fun k => (disjoint_classes j.authorized k).elim⟩
    · exact ⟨fun k => (disjoint_classes k j.authorized).elim, fun _ => (class_input_iff pinned _).mpr h⟩

end Silmaril.Logic.Lem.Numeric.Source.Whole.Proofs
