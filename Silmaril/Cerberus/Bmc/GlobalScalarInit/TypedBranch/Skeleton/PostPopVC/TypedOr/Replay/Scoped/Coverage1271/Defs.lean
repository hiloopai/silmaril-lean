module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271

open Silmaril.Logic.Smt (SE)

def operand : SE := Installed.scalar loadedSort "x5f3438395f35343321313034"
def orTerm (x y : SE) : SE :=
  .list [boolSort,.list [.atom "op",.atom "or",.list [boolSort,boolSort],boolSort],.list [x,y]]
def clause : SE := orTerm (recognized operand)
  (notTerm (orTerm (recognized operand) (notTerm (recognizedUnspecified operand))))

structure Linked (r : Result) : Type where
  goal : r.goal = 1271
  ref : r.ref = 7589
  support : r.sources = []
  conclusion : meaning r.terms r.ref = some clause
  operandRef : (r.packet.nodes[416]?).map (·.expanded) = some operand
  scopedConflict : ∃ e, r.table.lookup 1272 = some e ∧ e.ref = 114 ∧
    e.context.eraseDups = [(1275,7591)] ∧ e.sources = []

def link (r : Result) : Option (Linked r) := do
  let s ← r.packet.nodes[417]?
  let u ← r.packet.nodes[419]?
  guard (s.key == specifiedRecognizer && u.key == unspecifiedRecognizer && s.kids == [416] && u.kids == [416])
  match he : r.table.lookup 1272 with
  | none => none
  | some e =>
      if h : r.goal = 1271 ∧ r.ref = 7589 ∧ r.sources = [] ∧ meaning r.terms r.ref = some clause ∧
          (r.packet.nodes[416]?).map (·.expanded) = some operand ∧
          e.ref = 114 ∧ e.context.eraseDups = [(1275,7591)] ∧ e.sources = [] then
        some ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,⟨e,he,h.2.2.2.2.2⟩⟩
      else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271
