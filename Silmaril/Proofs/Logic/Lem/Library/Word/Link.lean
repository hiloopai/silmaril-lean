module

public import Silmaril.Logic.Lem.Library.Word.Link

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
open Core Elaboration

variable {b : Backend} {P : Profile} {D : TypeModel} {e : Symbol}

theorem realized {w v} (f : Extension w v) (h : e.Realized b P D w.frame) :
    e.Realized b P D v.frame := by
  obtain ⟨hd, c, lookup, val⟩ := h
  refine ⟨f.types_eq.trans hd, f.hom _ c, f.lookup lookup, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) e.scheme) c) δ).trans (val δ)

theorem named {w s d p v} (h : Declaration b P D w s d p v)
    (pub : p = e.publication) (key : find? b.target (s.key e.name) = some e) :
    Origin b.target s e d.val ∧ e.Realized b P D v := by
  cases h with
  | site _ empty _ => simp [pub, Symbol.publication] at empty
  | @symbol f _ origin _ value =>
    have same : f.name = e.name := List.cons.inj (congrArg Publication.values pub) |>.1
    have lookup : find? b.target (s.key f.name) = some f := by
      generalize d.val = node at origin
      cases origin with | intro found _ _ name _ _ _ _ => exact name ▸ found
    rw [same, key] at lookup
    cases Option.some.inj lookup
    exact ⟨origin, value⟩

theorem installed {r A inputs s d} (dev : DevelopmentWith r A inputs)
    (job : Job.install s d e.publication ∈ dev.files.jobs)
    (key : find? b.target (s.key e.name) = some e)
    (only : ∀ w v, (r.declaration w s d e.publication v ∨
      ∃ cs, r.declarationStep w s d e.publication v cs) → Declaration b P D w s d e.publication v) :
    Origin b.target s e d.val ∧ e.Realized b P D dev.world.frame := by
  obtain ⟨w, i, tail, _⟩ := dev.installed job
  have hr : w.rules = some r := (i.extension.comp tail).rules_eq.symm.trans dev.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  have proof := only _ _ (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)
  obtain ⟨origin, val⟩ := named proof rfl key
  exact ⟨origin, realized tail val⟩

end Silmaril.Logic.Lem.Library.Word.Proofs
