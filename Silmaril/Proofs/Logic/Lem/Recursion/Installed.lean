module

public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

public section

namespace Silmaril.Logic.Lem.Recursion.Source.Proofs

open Elaboration (DevelopmentWith Extension World)

variable {inputs : List Surface.File} {r : Elaboration.Rules} {D : Core.TypeModel}
  (b : DevelopmentWith r D inputs)

private theorem installed {s d p} (h : Elaboration.Installed b.world s d p) (only : Governed r d.val) :
    ∃ (w v : World) (f : Extension v b.world), Standard w.frame ∧
      (policy r.target).declaration w.frame s d p
        {v.frame with runtime := @Core.Model.reduct v.types _ _ f.hom (b.world.runtimeAt f.types_eq)} := by
  obtain ⟨w, i, f, _⟩ := h
  obtain ⟨r', hr, proof⟩ := i.justified
  have active := (f.rules_eq.trans i.extension.rules_eq).trans hr
  cases Option.some.inj (active.symm.trans b.files.extension.rules_eq)
  have on : w.rules.isSome := by simp [hr]
  refine ⟨w, i.world, f, ⟨w.dataLaw on, w.listsLaw on⟩, ?_⟩
  dsimp only [World.frame]
  rw [f.runtime_reduct]
  exact only _ _ _ _ _ proof

theorem declaredIn {path ts bs}
    (only : Governed r (.value (.recursive ts bs)))
    (ho : Elaboration.InSources inputs path (.value (.recursive ts bs)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧ Standard w.frame ∧
      Declares r.target w.frame s ⟨span, .value (.recursive ts bs)⟩ p
        {v.frame with runtime := @Core.Model.reduct v.types _ _ f.hom (b.world.runtimeAt f.types_eq)} := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, st, hd | ⟨_, _, _, _, _, _, bad, _⟩⟩ := installed b hj only
  · exact ⟨s, span, p, w, v, f, hp, st, hd⟩
  · cases bad

theorem requestedIn {path ts name auto}
    (only : Governed r (.directive (.termination ts name auto)))
    (ho : Elaboration.InSources inputs path (.directive (.termination ts name auto)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧
      Requested r.target w.frame s ⟨span, .directive (.termination ts name auto)⟩ p
        {v.frame with runtime := @Core.Model.reduct v.types _ _ f.hom (b.world.runtimeAt f.types_eq)} := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, _, ⟨_, _, _, _, _, _, bad, _⟩ | hd⟩ := installed b hj only
  · cases bad
  · exact ⟨s, span, p, w, v, f, hp, hd⟩

end Silmaril.Logic.Lem.Recursion.Source.Proofs
