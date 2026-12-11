module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Install
public import Silmaril.Logic.Lem.Pattern.Source.Read

/-! # Checking the rows of a supplied recursive signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Core Reconstruction.Expression

variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} (h : Header w s bs ps xs S e)
  {D : TypeModel} {O : @Pattern.Observations D} {M : Model w.frag} (R : Pattern.Resolver M ps.length)
  {X : Forms ps} {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

structure Member (i : Fin xs.length) (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag) where
  arms : Arms h R i
  full : arms.Exhaustive
  terms : ∀ j, (arms.sites (h.args.result i) j).Code w.frag
  rhs : ∀ j, let q := arms.sites (h.args.result i) j
    Read.Result w s.visible code ok q.locals q.ctx q.node (terms j)

/-- Failure of the sufficient cube test leaves the supplied
`Matrix.covers` route open. Neither route infers a recursive solution. -/
def member? (go : Elaboration.Recur w s.visible ps) (read : Read.Reader w s.visible code ok)
    (i : Fin xs.length) : Option (Member h R i code ok) := do
  let dom := Pattern.Expression.packed (inputs h.args i)
  let some A := Pattern.Source.arms? (ps := ps) R (peers xs S).val dom (h.rows i) | none
  let some ts := A.candidates? (Pattern.Linker.lower go) (h.args.result i) | none
  if full : Pattern.covered (A.clauses ts) = true then
    let rhs ← Read.children? (fun j => read _ _ ((h.rows i).get j).2.val (ts j))
    return ⟨A, A.of_covered ts full, ts, rhs⟩
  else none

def ordinary? (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (go : Elaboration.Recur w s.visible ps) (fuel : Nat) : Option (Matrix h R (ordinary ps)) := do
  let read := Read.read w s.visible (ps := ps) noForms (fun _ _ => True) (fun _ => Read.decline w s.visible _ _) fuel
  let ms ← Read.children? (member? h R go read)
  return {
    data, lists, code := noForms, ready := fun _ _ => True, licensed := fun op => nomatch op
    meaning := fun _ => noForms, realizes := fun _ {_ _ _} op => nomatch op
    exposes := Binding.ordinary_exposes
    arms := fun i => (ms i).arms, covers := fun i => (ms i).full
    tree := fun i j => ((ms i).rhs j).tree, meets := fun i j => ((ms i).rhs j).meets
  }

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
