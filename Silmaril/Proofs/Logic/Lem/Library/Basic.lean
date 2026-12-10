module

public import Silmaril.Logic.Lem.Library.Basic.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
public import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Library.Basic.Proofs
open Core Elaboration
variable {w v : World} {o : Op}

theorem lawAt {D : TypeModel} {c : v.frag.Const o.scheme} (h : v.types = D) (δ : TyEnv o.scheme.arity) :
    o.Law δ (v.runtimeAt h _ c δ) ↔ o.Law δ (v.runtime _ c δ) := by cases h; rfl

theorem realized (f : Extension w v) (h : o.Realized w.frame) : o.Realized v.frame := by
  obtain ⟨c, found, val⟩ := h
  refine ⟨f.hom _ c, f.lookup found, fun δ => (lawAt f.types_eq δ).mp ?_⟩
  have eq := congrFun (congrFun (congrFun f.runtime_reduct o.scheme) c) δ
  exact (congrArg (o.Law δ) eq).mpr (val δ)

private theorem extract {t s d before after p} (h : Declaration t before s d p after)
    (hp : p = structuralSite) : Specifies s .structural d ∧ Op.structural.Realized after := by
  cases h with
  | value spec _ law => exact ⟨spec, law⟩
  | unavailable | printer => cases congrArg Publication.values hp

theorem unavailableImport {t reg fs s d p x ascii sig path} (b : Build t reg w fs)
    (job : Job.install s d p ∈ b.files.jobs) (record : p.unavailable = some (x, ascii, sig))
    (separated : b.separated) (through : (publicNames b.exports).Resolves path (s.key x)) (a : Scheme) :
    IsEmpty (Shallow.Value b path a) := by
  obtain ⟨_, _, _, _, _, _, mem⟩ := b.unavailableSpec job record
  have absent := (b.noImplementation separated mem (.id _)).1
  refine ⟨fun v => ?_⟩
  have key := v.resolves.unique through
  cases v.found.symm.trans ((congrArg b.world.lookup key).trans absent)

theorem installed {r D fs s d} (b : DevelopmentWith r D fs)
    (only : ∀ w v, (r.declaration w s d structuralSite v ∨ ∃ cs, r.declarationStep w s d structuralSite v cs) →
      (rules r.target).declaration w s d structuralSite v)
    (job : Job.install s d structuralSite ∈ b.files.jobs) :
    Adapter.prover r.target = true ∧ Specifies s .structural d.val ∧ Op.structural.Realized b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr : w.rules = some r := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, proof⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  obtain ⟨ht, decl⟩ := only _ _ (proof.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)
  obtain ⟨spec, law⟩ := extract decl rfl
  exact ⟨ht, spec, realized tail law⟩

end Silmaril.Logic.Lem.Library.Basic.Proofs
