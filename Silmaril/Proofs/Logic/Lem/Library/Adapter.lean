module

public import Silmaril.Logic.Lem.Library.Adapter.Defs

public section
namespace Silmaril.Logic.Lem.Library.Adapter.Proofs
open Core Elaboration

variable {w v : World} {base : TypeModel} {e : Symbol}

theorem realized (f : Extension w v) (h : e.Realized base w.frame) :
    e.Realized base v.frame := by
  obtain ⟨hd, c, lookup, val⟩ := h
  refine ⟨f.types_eq.trans hd, f.hom _ c, f.lookup lookup, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) e.scheme) c) δ).trans (val δ)

theorem named {t before after s d p} (h : Declaration t base before s d p after)
    (named : p.values ≠ []) :
    ∃ e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base after := by
  cases h with
  | symbol source _ value => exact ⟨_, source, rfl, value⟩
  | opaqueType | imports | rename | representation => exact (named rfl).elim

theorem installed {t inputs s d p} (b : DevelopmentWith (rules t base) (Scalar.types base) inputs)
    (job : Job.install s d p ∈ b.files.jobs) (namedValue : p.values ≠ []) :
    ∃ before e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  obtain ⟨r, hr, proof⟩ := i.justified
  have same : some r = some (rules t base) :=
    hr.symm.trans ((i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq)
  cases Option.some.inj same
  obtain ⟨e, source, pub, value⟩ := named proof.2 namedValue
  exact ⟨_, e, source, pub, realized tail value⟩

theorem literal {n d : Nat} {Γ : Ctx n d} {node a} {u : Term w.frag Γ a} (f : Extension w v)
    (hd : w.types = Scalar.types base) (h : Literal (w.runtimeAt hd) Γ node a u) :
    Literal (v.runtimeAt (f.types_eq.trans hd)) Γ node a (u.map f.hom) := by
  cases h <;> constructor <;> intro δ ρ <;>
    simp only [Term.eval_map, f.runtimeAt_reduct hd] <;> apply_assumption

theorem checked_literal {w : World} {base : TypeModel} {t} (hr : w.rules = some (rules t base))
    (hd : w.types = Scalar.types base) {ns ps ls Γ node a}
    (u : Checked w ns ps ls Γ node a) (h : reserved node = true) :
    Literal (w.runtimeAt hd) Γ node a u.term := by
  obtain ⟨u, hu⟩ := u
  change Literal (w.runtimeAt hd) Γ node a u
  generalize he : u.erase = l at hu
  cases hu with
  | adapter v f r b hr' proof =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    obtain ⟨_, law⟩ := proof
    cases Term.erase_injective he
    exact literal f _ law
  | step v f r b cs hr' proof _ =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    exact proof.elim
  | _ => cases h

end Silmaril.Logic.Lem.Library.Adapter.Proofs
