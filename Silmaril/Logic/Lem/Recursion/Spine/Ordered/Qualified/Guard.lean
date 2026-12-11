module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Predicate
public import Silmaril.Logic.Lem.Recursion.Spine.Source

/-! # A residual class constraint witnessed by a binary guard -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (Scope)
open Classes.Adapter (Inventory)

/-- The canonical guard operation and the position of a function
parameter used as one of its two operands. -/
structure Guard where
  key : Elaboration.Key
  arg : Nat

def domain? {n} : Ty n → Nat → Option (Ty n)
  | .arr a _, 0 => some a
  | .arr _ b, j+1 => domain? b j
  | _, _ => none

/-- Compare a parameter to the current head or to a local computed
in a successor arm. Never infer from a shadowed operator or parameter. -/
def rowGuard? (s : Scope) (fn : String) (args : List String) (r : Row) : Option Guard := do
  let (other, locals, test) ← match rowPattern r.1.val, r.2.val with
    | .cons p q, .ite test .. => do
      let x ← binder p
      let y ← binder q
      pure (x, [x, y], test)
    | .add y 1, .letIn b ⟨_, .ite test ..⟩ => do
      let (x, _) ← Elaboration.bindingRhs b
      pure (x.val, [x.val, y.val], test)
    | _, _ => none
  let .binop ⟨_, .ident ⟨l, []⟩⟩ op ⟨_, .ident ⟨r, []⟩⟩ := test.val | none
  let x ← if l.val == other then some r.val else if r.val == other then some l.val else none
  guard ((op.val :: fn :: locals ++ args).Nodup)
  guard (Classes.Adapter.overloaded s.visible [op.val])
  let i ← args.finIdxOf? x
  return ⟨← s.visible.values.lookup op.val, i.val⟩

/-- Planning has only a lexical namespace. Installation must establish
the guard's actual class identity and recheck all source premises. -/
def comparison? (s : Scope) (b : Source.Binding) : Option Guard := do
  let .function fn args := b.head | none
  guard (s.pending.lookup fn.val).isNone
  let .cases (some _) [l, r] := b.body.val | none
  let names ← args.mapM binder
  let g ← rowGuard? s fn.val names l <|> rowGuard? s fn.val names r
  let p ← args[g.arg]?
  if let some (_, some _) := Elaboration.simple p then
    guard (!(Elaboration.Annotation.pattern p.val).isEmpty)
  return g

/-- A cons arm tests the head against a function parameter. Neither
the operator (including its module prefix) nor the parameter may be
shadowed. These are the original operands, in order. -/
inductive Membership (s : Scope) (b : Source.Binding) : Guard → Prop where
  | mk {fn ps names scrut rows hd tl x y pred yes no path u v k i} (row : Row) :
      b.head = .function fn ps → ps.mapM binder = some names →
      b.body.val = .cases (some scrut) rows → row ∈ rows →
      rowPattern row.1.val = .cons hd tl → binder hd = some x → binder tl = some y →
      row.2.val = .ite pred yes no → Classes.Adapter.Spine pred.val path [u, v] →
      Classes.Adapter.actualName u = some x → names[i]? = Classes.Adapter.actualName v →
      i < names.length → (path.root.val :: fn.val :: x :: y :: names).Nodup →
      s.visible.Resolves (Elaboration.components path) k → Membership s b ⟨k, i⟩

/-- Planning needs only the source scope. A pending specification
wins, and a monomorphic annotation needs no implicit dictionary. -/
def membership? (s : Scope) (b : Source.Binding) : Option {g // Membership s b g} := do
  match hb : b.head, hr : b.body.val with
  | .function fn ps, .cases (some _) rows =>
    guard ((s.pending.lookup fn.val).isNone && rows.length == 2)
    match hn : ps.mapM binder with
    | none => none
    | some names => rows.attach.findSome? fun ⟨row, hm⟩ => do
      match hp : rowPattern row.1.val, he : row.2.val with
      | .cons hd tl, .ite test .. =>
        match hx : binder hd, hy : binder tl with
        | some x, some y =>
          let ⟨(path, [u, v]), hs⟩ ← Classes.Adapter.spine test.val | none
          let i ← names.finIdxOf? (← Classes.Adapter.actualName v)
          let param ← ps[i.val]?
          if let some (_, some _) := Elaboration.simple param then
            guard (!(Elaboration.Annotation.pattern param.val).isEmpty)
          guard (Classes.Adapter.overloaded s.visible (Elaboration.components path))
          let ⟨k, hk⟩ ← (s.visible.resolve path.root.span (Elaboration.components path)).toOption
          if ok : Classes.Adapter.actualName u = some x ∧ names[i.val]? = Classes.Adapter.actualName v ∧
              (path.root.val :: fn.val :: x :: y :: names).Nodup then
            return ⟨⟨k, i.val⟩, .mk row hb hn hr hm hp hx hy he hs ok.1 ok.2.1 i.isLt ok.2.2 hk⟩
          else none
        | _, _ => none
      | _, _ => none
  | _, _ => none

/-- A formal is compared to the first component of a pair from
another formal. The original expression retains the operand order. -/
inductive KeyTest (s : Scope) (b : Source.Binding) : Guard → Nat → Prop where
  | mk {fn ps names scrut rows hd tl a v x y tail pred yes no op u z k i j} (row : Row) :
      b.head = .function fn ps → ps.mapM binder = some names →
      b.body.val = .cases (some scrut) rows → names[j]? = Classes.Adapter.actualName scrut →
      j < names.length → row ∈ rows → rowPattern row.1.val = .cons hd tl →
      rowPattern hd.val = .tuple [a, v] → binder a = some x → binder v = some y → binder tl = some tail →
      row.2.val = .ite pred yes no → pred.val = .binop u op z →
      ((names[i]? = Classes.Adapter.actualName u ∧ Classes.Adapter.actualName z = some x) ∨
       (names[i]? = Classes.Adapter.actualName z ∧ Classes.Adapter.actualName u = some x)) →
      i < names.length → i ≠ j → (op.val :: fn.val :: x :: y :: tail :: names).Nodup →
      s.visible.values.lookup op.val = some k → KeyTest s b ⟨k, i⟩ j

def keyTest? (s : Scope) (b : Source.Binding) : Option {p : Guard × Nat // KeyTest s b p.1 p.2} := do
  match hb : b.head, hr : b.body.val with
  | .function fn ps, .cases (some scrut) rows =>
    guard ((s.pending.lookup fn.val).isNone && rows.length == 2)
    match hn : ps.mapM binder with
    | none => none
    | some names =>
      let j ← names.finIdxOf? (← Classes.Adapter.actualName scrut)
      rows.attach.findSome? fun ⟨row, hm⟩ => do
        match hp : rowPattern row.1.val, he : row.2.val with
        | .cons hd tl, .ite test .. =>
          match ht : rowPattern hd.val, hq : test.val with
          | .tuple [a, v], .binop u op z =>
            let ⟨x, hx⟩ ← (binder a).attach
            let ⟨y, hy⟩ ← (binder v).attach
            let ⟨tail, hc⟩ ← (binder tl).attach
            let l ← Classes.Adapter.actualName u
            let r ← Classes.Adapter.actualName z
            let i ← names.finIdxOf? (if l == x then r else l)
            let param ← ps[i.val]?
            if let some (_, some _) := Elaboration.simple param then
              guard (!(Elaboration.Annotation.pattern param.val).isEmpty)
            guard (Classes.Adapter.overloaded s.visible [op.val])
            let ⟨k, hk⟩ ← (s.visible.values.lookup op.val).attach
            if lex : (op.val :: fn.val :: x :: y :: tail :: names).Nodup ∧ i.val ≠ j.val ∧
                names[j.val]? = Classes.Adapter.actualName scrut then
              if operands : (names[i.val]? = Classes.Adapter.actualName u ∧ Classes.Adapter.actualName z = some x) ∨
                  (names[i.val]? = Classes.Adapter.actualName z ∧ Classes.Adapter.actualName u = some x) then
                return ⟨(⟨k, i.val⟩, j.val), .mk row hb hn hr lex.2.2 j.isLt hm hp ht
                  hx hy hc he hq operands i.isLt lex.2.1 lex.1 hk⟩
              else none
            else none
          | _, _ => none
        | _, _ => none
  | _, _ => none

def guard? (s : Scope) (b : Source.Binding) : Option Guard :=
  comparison? s b <|> (membership? s b).map Subtype.val <|> (keyTest? s b).map (·.val.1) <|> do
    guard (s.pending.lookup (Source.name b)).isNone
    let p ← probe? s b
    return ⟨p.val.2, 0⟩

def publication (s : Scope) (b : Source.Binding) : Elaboration.Publication :=
  if (guard? s b).isSome then Classes.Adapter.definitionNames (Source.name b)
  else {values := [Source.name b]}

def scheme {n} (req : Classes.Requirement n) (t : Ty n) : Classes.Qualified := ⟨⟨n, t⟩, [req]⟩

/-- A polymorphic homogeneous comparison before specialization at the
key. Additional parameters of the caller do not occur in this scheme. -/
def keySignature (c : Classes.Class) :=
  scheme (n := 1) ⟨c, 0⟩ (.arr (.param 0) (.arr (.param 0) .bool))

/-- The nominal class and parameter come from the method or qualified
definition at the canonical key. An inline replacement of a method
preserves the requirement even if its body ignores the dictionary. -/
def Guard.signature (g : Guard) (ctx : Classes.Adapter.Context) : Option Classes.Qualified :=
  match ctx.methods.lookup g.key with
  | some ⟨c, i⟩ => some (c.signature i)
  | none => ctx.qualified.lookup g.key

/-- A frozen signature or a source guard authorizes the prefix. In the
unsigned case the tested operand must contain the constrained parameter. -/
inductive Basis (frame : Elaboration.Frame) (info : Inventory) (s : Scope) (src : Source.Binding) (ps : List String)
    (t : Ty ps.length) (req : Classes.Requirement ps.length) : Prop where
  | signed :
      info.specs.lookup (s.key (Source.name src)) = some (ps, scheme req t) →
      s.pending.lookup (Source.name src) = some ⟨ps, .arr req.goal.dict t⟩ →
      s.visible.values.lookup (Source.name src) = some (s.key (Source.name src)) → Basis frame info s src ps t req
  | inferred (g : Guard) (a : Ty ps.length) :
      info.specs.lookup (s.key (Source.name src)) = none → s.pending.lookup (Source.name src) = none →
      Specification s (Source.name src) ⟨ps, t⟩ → comparison? s src = some g → domain? t g.arg = some a →
      (Elaboration.Signature.mk ps a).UsesParams →
      g.signature info.context = some (scheme req (.arr a (.arr a .bool))) → Basis frame info s src ps t req
  | member (g : Guard) (a : Ty ps.length) :
      info.specs.lookup (s.key (Source.name src)) = none → s.pending.lookup (Source.name src) = none →
      Specification s (Source.name src) ⟨ps, t⟩ → Membership s src g → domain? t g.arg = some (.list a) →
      (Elaboration.Signature.mk ps a).UsesParams →
      g.signature info.context = some (scheme req (.arr a (.arr (.list a) .bool))) → Basis frame info s src ps t req
  | keyed (g : Guard) (j : Nat) (v : Ty ps.length) :
      info.specs.lookup (s.key (Source.name src)) = none → s.pending.lookup (Source.name src) = none →
      Specification s (Source.name src) ⟨ps, t⟩ → KeyTest s src g j →
      domain? t g.arg = some (.param req.param) → domain? t j = some (.list (.prod (.param req.param) v)) →
      g.signature info.context = some (keySignature req.cls) →
      Basis frame info s src ps t req

  | residual :
      info.specs.lookup (s.key (Source.name src)) = none → s.pending.lookup (Source.name src) = none →
      Specification s (Source.name src) ⟨ps, t⟩ → Residual frame info s src t req →
      Basis frame info s src ps t req

theorem Basis.pending {frame info s src ps t req sig} (h : Basis frame info s src ps t req)
    (hp : s.pending.lookup (Source.name src) = some sig) :
    Elaboration.Signature.mk ps (.arr req.goal.dict t) = sig := by
  cases h <;> simp_all

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
