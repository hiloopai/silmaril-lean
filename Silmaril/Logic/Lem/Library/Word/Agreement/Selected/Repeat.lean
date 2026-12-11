module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Repeat

/-! # Recover a polymorphic repetition function in a Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected
open Core Elaboration CrossTarget
open Recursion.NatMatch (Kind)

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)

/-- Any selected singleton recursion at this pending scheme can only
have passed the repetition-arm checks. The name need not be List.replicate. -/
theorem replicate {s sp ts b p a}
    (job : Job.install s ⟨sp, .value (.recursive ts [b])⟩ p ∈ d.development.files.jobs)
    (pending : s.pending.lookup (Recursion.Source.name b) = some ⟨[a], Kind.repeat.type⟩) :
    ∃ c : (world d).frag.Const ⟨1, Kind.repeat.type⟩, (world d).lookup (s.key (Recursion.Source.name b)) = some ⟨_,c⟩ ∧
      (world d).runtime _ c = fun (δ : TyEnv 1) => @List.replicate (δ 0).carrier :=
  Proofs.replicate d job pending

abbrev RepeatAt (k : Key) :=
  {c : (world d).frag.Const ⟨1, Kind.repeat.type⟩ // (world d).lookup k = some ⟨_,c⟩ ∧
    (world d).runtime _ c = fun (δ : TyEnv 1) => @List.replicate (δ 0).carrier}

def repeatAt? (k : Key) : Option (RepeatAt d k) :=
  (jobs d).attach.findSome? fun j => do
    let ⟨.install s ⟨_, .value (.recursive _ [b])⟩ _, job⟩ := j | none
    let n := Recursion.Source.name b
    let ⟨[a], _⟩ ← s.pending.lookup n | none
    if ok : s.key n = k ∧ s.pending.lookup n = some ⟨[a], Kind.repeat.type⟩ then
      let v ← Shallow.value? d.development k ⟨1, Kind.repeat.type⟩
      if same : v.key = k then
        have found := (congrArg (world d).lookup same.symm).trans v.found
        return ⟨v.symbol, found, by
          obtain ⟨c, hc, law⟩ := replicate d job ok.2
          cases Option.some.inj (found.symm.trans ((congrArg (world d).lookup ok.1.symm).trans hc))
          exact law⟩
      else none
    else none

def repeat? (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss) (k : Key) :
    Option (Compound.Registered (world hol) (world isa) k) := do
  let x ← repeatAt? hol k
  let y ← repeatAt? isa k
  return ⟨⟨_, x.val, y.val, heq_of_eq (x.property.2.trans y.property.2.symm)⟩, x.property.1, y.property.1⟩

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
