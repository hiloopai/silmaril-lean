module

public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # Kernel check of a nominal witness family with a guarded alternative -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Checkers

open Shallow
set_option maxRecDepth 16384
set_option Elab.async false

lem_file input "a.lem" => "type cell = | Bit of bool
  type binding = Pair of cell * bool | Empty
  indreln [P : binding -> bool witness type W; check chk;]
  pair : forall flag x. flag ==> P (Pair x flag)
  and empty : forall. true ==> P Empty"

def group : List Surface.Relation × List Surface.Rule :=
  let d : Option Surface.Decl := input.val.head?.bind (fun f => f.decls[2]?)
  match d with
  | some ⟨_, .relations _ rs rules⟩ => (rs, rules)
  | _ => ([], [])

theorem occurrence : Elaboration.InSources input.val ["A"] (.relations .all group.1 group.2) :=
  ⟨_, .head _, "A", rfl, .tail (.tail .head)⟩

/-- The returned source development interprets the predicate, both
constructors and the checker for that very rule group. -/
def Verified {ss} (_ : Parsed ss) (t : Surface.Target) : Prop :=
  ∃ d, Standard.linkSources t ss (some Standard.fullPredicates) = .ok d ∧
    Source.Adapter.Realized d.development.world ["A"] group.1 group.2

theorem verified (t : Surface.Target) (active : Elaboration.selected t .all)
    (ok : (Standard.linkFiles t input.val (some Standard.fullPredicates)).toOption.isSome) :
    Verified input t :=
  ⟨_, input.standardWith_ok ok, (input.standardWith t _ ok).relations occurrence active⟩

theorem hol : Verified input .hol := verified .hol rfl (by lem_rfl)
theorem isabelle : Verified input .isabelle := verified .isabelle rfl (by lem_rfl)

end Silmaril.Logic.Lem.Indreln.Examples.Checkers
