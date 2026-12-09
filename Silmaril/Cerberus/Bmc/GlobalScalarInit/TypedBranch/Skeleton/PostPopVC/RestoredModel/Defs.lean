module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs

/-! Finite readouts of the first actual enumerator SAT model, obtained after
pop. The replay authenticates the object and no-completion policy. This
checker neither fills missing observations nor authenticates solver status. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel

open Silmaril.Logic.Smt

abbrev Readout := Nat × Bool

structure Sample where
  queue : List Readout
  body : List Readout
  memory : List Readout
  conjunction : Readout
  negation : Readout
  simplified : Readout

def readout : SE → Option Readout
  | .list [r, .atom "true"] => return (← nat r, true)
  | .list [r, .atom "false"] => return (← nat r, false)
  | _ => none

def decodeForm (form : SE) : Option Sample := do
  let .list [.atom "restored-model-v1",
    .list [.atom "stage", .atom "first-enumerator-sat-revalidated-after-pop"],
    .list [.atom "queue", .list q], .list [.atom "body", .list b], .list [.atom "memory", .list m],
    .list [.atom "aggregate", c, n, p]] := form | none
  return ⟨← q.mapM readout, ← b.mapM readout, ← m.mapM readout,
    ← readout c, ← readout n, ← readout p⟩

def decode (input : String) : Option (Capture × Sample) := do
  if input.utf8ByteSize > 64 * 1024 then none else
    let some [c, sample] := readForms input.toUTF8.data.toList | none
    return (← PostPopVC.decodeForm c, ← decodeForm sample)

/-- The complete prefix is read in slot order. All observed aliases of a term
must agree. Unobserved terms (including the tracker) are left as `none`. -/
def table (c : Capture) (s : Sample) : Option (Array (Option Bool)) := do
  let items := s.body ++ s.memory
  let allPositive := items.all Prod.snd
  if !(PostPopVC.check c && s.queue == c.postPop.map (fun r => (r, true)) &&
      s.body.map Prod.fst == c.body && s.memory.map Prod.fst == c.memory &&
      s.conjunction == (c.conjunction, allPositive) &&
      s.negation == (c.negation, !allPositive) && s.simplified == (c.payload, !allPositive)) then none else
    (s.queue ++ items ++ [s.conjunction, s.negation, s.simplified]).foldlM (fun t (i,b) => do
      match t[i]? with
      | some (some v) => if v == b then some t else none
      | some none => some (t.set! i (some b))
      | none => none) (Array.replicate c.terms.size none)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel
