module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Plan

/-! # Checking source substitutions against the selected carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers
open Core Elaboration

variable {D : TypeModel} {heads : List TypeCtor}

/-- Compare the exact saturated types. Phantom parameters count towards
arity. Comparing backend spellings or a few ground instances would not
justify the equation required by the policy. -/
def Binding.verify (b : Binding D heads) {n : Nat} (a rhs : Ty n) : Option (PLift (EqualAt D a rhs)) :=
  if slots : b.head.arity = n ∧ b.head.numArity = 0 then
    let ν := fun i : Fin b.head.numArity => (i.cast slots.2).elim0 (α := Nat)
    let args := fun i : Fin b.head.arity => Ty.param (i.cast slots.1)
    if matchesTypes : a = .named b.head ν args ∧ rhs = b.rhs.subst args then
      some ⟨by rw [matchesTypes.1, matchesTypes.2]; exact b.inst ν args⟩
    else none
  else none

def proposal (t : Surface.Target) (bs : List (Binding D heads)) (s : Scope) :
    (node : Surface.DeclNode) → Option (Check {k // Site t D s node k})
  | .directive (.typeRep dst p xs rhs) => do
    let c ← s.visible.typeAt (components p)
    let b ← bs.find? fun b => decide (b.head = c)
    return do
      let input ← typeInputs s.visible p xs rhs
      if active : t == dst then
        let some ⟨eq⟩ := b.verify input.a input.b
          | reject rhs.span "type replacement disagrees with the selected carrier"
        return ⟨_, .mk active input.subject input.params input.unique input.source input.replacement eq⟩
      else reject rhs.span "type replacement not selected"
  | _ => none

/-- Only listed nominal subjects are claimed. Check the original source
again during installation. The semantic frame stays unchanged. -/
def adapter (t : Surface.Target) (bs : List (Binding D heads)) : Adapter (rules t) D := fun r i => {
  plan t s d := (proposal t bs s d.val).map (·.map fun k => annotateKey k.val)
  install w hr hd s d p _ :=
    (proposal t bs s d.val).map fun result => result.bind fun ⟨k, h⟩ =>
      if pub : p = annotateKey k then
        .ok ⟨w, .id w, r, hr, i.rules.2.2.1 _ _ _ _ _ ⟨k, (hd.symm ▸ h : Site t w.types s d.val k), pub, rfl⟩⟩
      else reject d.span "incorrect carrier publication" }

end Silmaril.Logic.Lem.Directives.Linker.Carriers
