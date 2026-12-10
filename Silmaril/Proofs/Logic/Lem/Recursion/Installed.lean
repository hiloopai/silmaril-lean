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
        f.reductFrame := by
  obtain ⟨w, i, f, _⟩ := h
  obtain ⟨r', hr, proof⟩ := i.justified
  have active := (f.rules_eq.trans i.extension.rules_eq).trans hr
  cases Option.some.inj (active.symm.trans b.files.extension.rules_eq)
  have on : w.rules.isSome := by simp [hr]
  refine ⟨w, i.world, f, ⟨w.dataLaw on, w.listsLaw on⟩, ?_⟩
  rw [f.reductFrame_eq]
  exact only _ _ _ _ _ (proof.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)

theorem declaredIn {path ts bs}
    (only : Governed r (.value (.recursive ts bs)))
    (ho : Elaboration.InSources inputs path (.value (.recursive ts bs)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧ Standard w.frame ∧
      Declares r.target w.frame s ⟨span, .value (.recursive ts bs)⟩ p
        f.reductFrame := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, st, hd | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩⟩ := installed b hj only
  · exact ⟨s, span, p, w, v, f, hp, st, hd⟩
  · cases bad
  · cases bad

theorem requestedIn {path ts name auto}
    (only : Governed r (.directive (.termination ts name auto)))
    (ho : Elaboration.InSources inputs path (.directive (.termination ts name auto)))
    (ht : Elaboration.selected r.target ts = true) :
    ∃ (s : Elaboration.Scope) (span : Surface.Span) (p : Elaboration.Publication)
      (w v : World) (f : Extension v b.world), s.path = path ∧
      Requested r.target w.frame s ⟨span, .directive (.termination ts name auto)⟩ p
        f.reductFrame := by
  obtain ⟨s, span, p, hp, _, hj⟩ := b.adapted ho ht rfl
  obtain ⟨w, v, f, _, (hg | hc) | hd | hi⟩ := installed b hj only
  · obtain ⟨_, _, _, _, _, _, bad, _⟩ := hg
    cases bad
  · obtain ⟨_, _, _, _, _, _, bad, _⟩ := hc
    cases bad
  · exact ⟨s, span, p, w, v, f, hp, hd⟩
  · obtain ⟨_, _, _, _, _, bad, _⟩ := hi
    cases bad

end Silmaril.Logic.Lem.Recursion.Source.Proofs
