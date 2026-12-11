module

public import Silmaril.Logic.Lem.Recursion.Source.Naturals
public import Silmaril.Logic.Lem.Recursion.Spine.Infer

/-! # Check supplied schemes or propose them with one simultaneous unification -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Unsigned
open Elaboration (Check reject Scope World)
open Spine.Infer (TypeHint Locals Problem)

/-- Use exactly the absent signatures in first-occurrence order.
The original bindings, including every ascription, go to the ordinary
row and descent checker. No solution or equation is taken on trust. -/
def check (w : World) (s : Scope) (fuel : Nat) (span : Surface.Span) (bs : List Binding)
    (ps : List String) (adds : Schemes) :
    Check {q : Accepted w (scope s adds) bs ps // Inputs w s bs q.header} := do
  if ok : adds ≠ [] ∧ adds.map Prod.fst = Naturals.missing s bs ∧ ∀ e ∈ adds, Fresh w s e then
    let env := scope s adds
    for b in bs do
      if let .function x _ := b.head then
        if (adds.lookup x.val).isSome && reserved (w := w) (s := env) (.ident ⟨x, []⟩) then
          reject x.span "reserved unsigned recursive name"
    let q ← admitIn ps w env fuel span bs
    if exactNames : q.header.names = (bs.map name).eraseDups ∧ ∀ i, isList (q.header.sig.dom i) = true then
      return ⟨q, .unsigned _ ok.1 ok.2.1 ok.2.2 exactNames.1 exactNames.2⟩
    else reject span "expected the original group of list functions"
  else reject span "expected fresh, unambiguous schemes for exactly the unsigned members"

namespace Infer

def element (i : Nat) : TypeHint := .var (3 * i)
def input (i : Nat) : TypeHint := .var (3 * i + 1)
def output (i : Nat) : TypeHint := .var (3 * i + 2)
def arrow (i : Nat) := Inference.Pattern.arrow (input i) (output i)

/-- Only a proposal. Use the same metavariables for every occurrence
of a member. Pattern variables precede the matched argument and peers. -/
def constrain (w : World) (s : Scope) (fuel : Nat) (xs : List String)
    (peers : Locals) (st : Nat × Problem) (b : Binding) : Option (Nat × Problem) := do
  let .function f [arg] := b.head | none
  let i := xs.idxOf f.val
  let rhs := fun (ls : Locals) (st : Nat × Problem) (e : Surface.Expr) => do
    let (next, cs) ← Spine.Infer.constrain w s.visible ls fuel st.1 e (output i)
    pure (next, cs ++ st.2)
  let row := fun (ls : Locals) (st : Nat × Problem) (r : Spine.Row) => do
    let list : TypeHint := .con .list fun _ => element i
    let st := (st.1, (input i, list) :: st.2)
    if Spine.rowPattern r.1.val matches .list [] then return ← rhs ls st r.2
    let (hd, tl, e) ← Spine.Infer.simpleRow? [r]
    rhs ((tl, input i) :: (hd, element i) :: ls) st e
  if let some x := Spine.Clauses.plain? arg then
    let ls := (x, input i) :: peers
    if let .cases (some _) arms := b.body.val then
      arms.foldlM (row ls) st
    else rhs ls st b.body
  else row peers st (arg, b.body)

end Infer

/-- Solve one problem for unannotated unary list clauses and matches.
Pending types participate in the problem and must be recovered exactly.
Rechecking with rigid parameters is mandatory, even after unification. -/
def propose (w : World) (s : Scope) (fuel : Nat) (bs : List Binding) : Option Schemes := do
  let xs := (bs.map name).eraseDups
  let peers := xs.zipIdx.map fun (x, i) => (x, Infer.arrow i)
  let first := xs.findSome? (fun x => s.pending.lookup x)
  let params := first.map (·.params)
  guard (xs.all fun x => (s.pending.lookup x).all fun sig => some sig.params == params)
  let start := 3 * xs.length
  let cs := peers.filterMap fun (x, a) =>
    (s.pending.lookup x).map fun sig => (a, Inference.instantiate sig.scheme start)
  let (_, cs) ← bs.foldlM (Infer.constrain w.signatures s fuel xs peers)
    (start + (params.getD []).length, cs)
  let μ ← Inference.solve cs
  let mut adds := []
  for (x, a) in peers do
    let ty := Inference.Pattern.scheme (a.subst μ)
    let ps := params.getD (Elaboration.inferredNames ty.arity)
    if eq : ty.arity = ps.length then
      let sig := (Elaboration.asSignature ps ty eq).val
      if let some old := s.pending.lookup x then
        guard (sig = old)
      else adds := (x, sig) :: adds
    else return ← none
  return adds.reverse

end Silmaril.Logic.Lem.Recursion.Source.Unsigned
