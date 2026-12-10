module

public import Silmaril.Logic.Lem.Standard.Thms

/-! # Resolving structural equality in the standard Isabelle profile -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open Library.Basic (Op structuralSite)

/-- Test the publication and its saved module scope. -/
def structuralJob : Elaboration.Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.path = ["Basic_classes"] ∧ p = structuralSite)
  | _ => false

theorem structural_job {jobs : List Elaboration.Job} (hit : jobs.any structuralJob) :
    ∃ s l x ascii t, Elaboration.Job.install s ⟨l, .spec x ascii t⟩ structuralSite ∈ jobs ∧
      s.path = ["Basic_classes"] := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, yes⟩ := List.any_eq_true.mp hit <;> try cases yes
  cases n <;> try cases yes
  obtain ⟨scope, rfl⟩ := of_decide_eq_true yes; exact ⟨s, l, _, _, _, mem, scope⟩

/-- Resolve a public spelling at the exact scheme, then check its
canonical key. A successful lookup carries the law from the installation.
Neither the predicate interpretation nor any comparator is evaluated. -/
def structural? {ss} (d : Standard.Linked .isabelle ss) (path : Elaboration.Key := Op.structural.key) :
    Option {c : d.development.world.frag.Const Op.structural.scheme //
      Op.structural.Realized d.development.world.frame ∧
      d.development.world.lookup Op.structural.key = some ⟨_, c⟩} := do
  let x ← Shallow.value? d.development path Op.structural.scheme
  if key : x.key = Op.structural.key then
    if hit : d.development.files.jobs.any structuralJob then
      return ⟨x.symbol, by
        obtain ⟨_, _, _, _, _, job, scope⟩ := structural_job hit
        exact ⟨(d.structural job scope).2, (congrArg _ key.symm).trans x.found⟩⟩
    else none
  else none

end Silmaril.Logic.Lem.ToIsabelle.Basic
