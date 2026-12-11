module

public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check
public import Silmaril.Logic.Lem.Elaboration.Code.Annotations
public import Silmaril.Logic.Lem.Classes.Adapter.Structured.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Signature proposals for unsigned recursive list functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine
open Core

/-- Separate only the empty-list row. The subsequent cons check rejects
a second nil or a catch-all at any position. -/
structure NilRow (rows : List Row) where
  before : List Row
  arm : Row
  after : List Row
  empty : rowPattern arm.1.val = .list []
  order : rows = before ++ arm :: after

def takeNil? : (rows : List Row) → Option (NilRow rows)
  | [] => none
  | r :: rs =>
    match h : rowPattern r.1.val with
    | .list [] => some ⟨[], r, rs, h, rfl⟩
    | _ => do
      let n ← takeNil? rs
      return ⟨r :: n.before, n.arm, n.after, n.empty, congrArg (List.cons r) n.order⟩

namespace Infer
abbrev TypeHint := Inference.Pattern 0
abbrev Problem := Inference.Equations (@Inference.Head.arity 0)
abbrev Locals := List (String × TypeHint)

/-- Generate constraints for a result at an expected type. Unresolved
overloaded operations supply no equations. Only the active checker
can authorize them once their surrounding types have been inferred. -/
def constrain (w : Elaboration.World) (ns : Elaboration.Namespace) (ls : Locals)
    (fuel start : Nat) (e : Surface.Expr) (expected : TypeHint) : Option (Nat × Problem) := do
  let k + 1 := fuel | none
  if let some t := Elaboration.resolveExpr w ns fuel (ls.map Prod.fst) e then
    let g := Inference.generate (fun i => (ls[i.val]'(by simpa using i.isLt)).2) start t.val
    return (g.next, (g.type, expected) :: g.constraints)
  let go := constrain w ns ls k
  match e.val with
  | .app l r =>
    let (n, xs) ← go (start + 1) l (Inference.Pattern.arrow (.var start) expected)
    let (m, ys) ← go n r (.var start)
    return (m, xs ++ ys)
  | .ite c t f =>
    let (n, xs) ← go start c (.con .bool Fin.elim0)
    let (m, ys) ← go n t expected
    let (o, zs) ← go m f expected
    return (o, xs ++ ys ++ zs)
  | .cons l r => go start ⟨e.span, Elaboration.operatorApp l ⟨l.span, "::"⟩ r⟩ expected
  | .paren x | .block x => go start x expected
  | .binop .. | .lit (.num ..) => return (start, [])
  | _ => none

/-- Names available for constraint generation from a single cons row.
More complex head patterns belong to the active pattern checker. -/
def simpleRow? (rows : List Row) : Option (String × String × Surface.Expr) := do
  let [row] := rows | none
  let .cons hd tl := rowPattern row.1.val | none
  let (x, none) ← Elaboration.simple hd | none
  let (xs, none) ← Elaboration.simple tl | none
  return (x.val, xs.val, row.2)

/-- One monotype for all calls. Metavariables zero and one denote
the list element and the result. For a single structured head, use
the pattern checker's binding order and equations if the parameters
and empty row do not already determine a ground scheme. -/
def propose (w : Elaboration.World) (s : Elaboration.Scope) (b : Source.Binding) : Option Core.Scheme := do
  let .function fn args := b.head | none
  let .cases (some ⟨_, .ident ⟨param, []⟩⟩) terms := b.body.val | none
  let z ← takeNil? terms
  let rows := z.before ++ z.after
  guard (!rows.isEmpty)
  let fuel := 4 * (b.body.span.stop.offset - b.body.span.start.offset + 1)
  let args ← args.mapM Elaboration.simple
  let params ← args.zipIdx.mapM fun ((q, ann), i) => do
    let t : TypeHint ← match ann with
      | none => pure (.var (i+2))
      | some a => do
        let a ← (Elaboration.lowerTypeIn s.visible [] fuel a).toOption
        pure (Inference.Pattern.encode Inference.Pattern.rigid a.val)
    pure (q.val, t)
  let input ← params.lookup param.val
  let list : TypeHint := .con .list (fun _ => .var 0)
  let output : TypeHint := .var 1
  let self := params.foldr (fun p t => Inference.Pattern.arrow p.2 t) output
  let ls := params ++ [(fn.val, self)]
  let go := constrain w.signatures s.visible
  let (n, baseEq) ← go ls fuel (2 + args.length) z.arm.2 output
  let baseEq := (input, list) :: baseEq
  match simpleRow? rows with
  | some (x, xs, rhs) =>
    let (_, stepEq) ← go ((xs, list) :: (x, .var 0) :: ls) fuel n rhs output
    let μ ← Inference.solve (baseEq ++ stepEq)
    return Inference.Pattern.scheme (self.subst μ)
  | none =>
    let μ ← Inference.solve baseEq
    let ty := Inference.Pattern.scheme (self.subst μ)
    if ty.arity == 0 then return ty
    let [row] := rows | none
    let .cons hd tl := rowPattern row.1.val | none
    let (xs, none) ← Elaboration.simple tl | none
    let read := Classes.Adapter.Structured.signatures w s.visible fuel
    let (bs, st) ← Lem.Pattern.Linker.Constraints.visitUsing w s.visible read false
      (ls.map Prod.fst) hd (.var 0) {next := n}
    guard (xs.val :: bs.map Prod.fst).Nodup
    let (_, stepEq) ← go ((xs.val, list) :: bs ++ ls) fuel st.next row.2 output
    let μ ← Inference.solve (baseEq ++ st.equations ++ stepEq)
    return Inference.Pattern.scheme (self.subst μ)

/-- A fully written telescope can name rigid parameters shared across
the arguments, result and both arms, even with nested matches. -/
def annotated (s : Elaboration.Scope) (b : Source.Binding) : Option Elaboration.Signature := do
  let .function _ args := b.head | none
  let r ← b.annotation
  let (_, e) ← Elaboration.bindingRhs b
  let ps := Elaboration.annotationParams e.val
  let read := fun t : Surface.Ty =>
    (Elaboration.lowerTypeIn s.visible ps (t.span.stop.offset - t.span.start.offset + 1) t).toOption.map Subtype.val
  let dom ← args.mapM fun p => do
    let (_, some t) ← Elaboration.simple p | none
    read t
  let sig : Elaboration.Signature := ⟨ps, dom.foldr Ty.arr (← read r)⟩
  guard sig.UsesParams
  return sig

/-- A closed nil row and one monomorphic instance for the recursive name. Constructor tags,
ascriptions and visible plain method types constrain all original rows.
A numeral by itself gives no carrier. Require every slot to be solved. -/
def closed? (w : Elaboration.World) (s : Elaboration.Scope) (b : Source.Binding) : Option Core.Scheme := do
  let .function fn params := b.head | none
  let .cases (some ⟨_, .ident ⟨x, []⟩⟩) rows := b.body.val | none
  let z ← takeNil? rows
  let _ ← Clauses.closedBase? z.arm.2.val
  let fuel := 4 * (b.body.span.stop.offset - b.body.span.start.offset + 1)
  let read := Classes.Adapter.Structured.signatures w s.visible fuel
  let visit := Lem.Pattern.Linker.Constraints.visitUsing w s.visible read false
  let ((ds, ps), st) ← Lem.Pattern.Linker.Constraints.arguments (params.map (visit [])) {next := 1}
  let input ← ps.lookup x.val
  let self := ds.foldr Inference.Pattern.arrow (.var 0)
  let outer := ps ++ [(fn.val, self)]
  let st ← rows.foldlM (init := st) fun (st : Lem.Pattern.Linker.Constraints.Shape 0) (pat, e) => do
    let (bs, st) ← visit (outer.map Prod.fst) pat input st
    let ls := bs ++ outer
    let rhs := match e.val with
      | .cons l r => ⟨e.span, Elaboration.operatorApp l ⟨l.span, "::"⟩ r⟩
      | _ => e
    let u ← Elaboration.matrixHint w s.visible (ls.map Prod.fst) fuel rhs
    let g := Inference.generate (Lem.Pattern.Linker.Constraints.context ls) st.next u
    return ⟨g.next, (g.type, .var 0) :: g.constraints ++ st.equations⟩
  let sol ← st.solveClosed
  return ⟨0, ← Lem.Pattern.Linker.Constraints.known (self.subst sol.subst)⟩

def unsigned (w : Elaboration.World) (s : Elaboration.Scope) (b : Source.Binding) :
    Option Elaboration.Signature :=
  annotated s b <|> do
    let ty ← propose w s b <|> closed? w s b
    return (Elaboration.asSignature (Elaboration.inferredNames ty.arity) ty
      (by simp [Elaboration.inferredNames])).val

end Infer

/-- Select a type *before* checking the two declaration premises.
No term or evidence from the proposal world is used to lower a body. -/
def signature (w : Elaboration.World) (s : Elaboration.Scope) (b : Source.Binding) :
    Elaboration.Check {sig // Specification s (Source.name b) sig} := do
  let x := Source.name b
  match spec : s.pending.lookup x with
  | some sig =>
    if vis : s.visible.values.lookup x = some (s.key x) then
      return ⟨sig, .signed spec vis⟩
    else Elaboration.reject b.body.span "conflicting recursive name"
  | none =>
    if ok : s.available x ∧
        (s.exports.values.lookup x = none ∧ s.visible.values.lookup x ≠ some (s.key x)) ∧
        s.visible.constructorAt [x] = none then
      -- A new local can shadow an opened value at a different key.
      -- Test reservations for that local spelling. Keep the original
      -- namespace when checking both arms and all qualified references.
      let scope := if (s.visible.values.lookup x).isSome then (s.bind x).visible else s.visible
      if w.rules.any (fun r => r.reserved scope (.ident ⟨⟨b.body.span, x⟩, []⟩)) then
        Elaboration.reject b.body.span "reserved unsigned recursive name"
      let some sig := Infer.unsigned w s b | Elaboration.reject b.body.span "cannot infer recursive list signature"
      if clear : TupleShape.clear sig.result then
        return ⟨sig, .inferred spec ok.1 ok.2.1 ok.2.2 clear⟩
      else Elaboration.reject b.body.span "recursive list signature needs tuple grouping"
    else Elaboration.reject b.body.span "conflicting unsigned recursive name"

end Silmaril.Logic.Lem.Recursion.Spine
