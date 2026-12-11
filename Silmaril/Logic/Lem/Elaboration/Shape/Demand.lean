module

public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern
public import Silmaril.Logic.Lem.Pattern.Expression.Source

/-! # Grouping demanded by lexical uses of a bare function parameter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

/-- A local shadows a constructor. A bare constructor with an arrow
scheme also binds a variable. A nullary constructor binds nothing. -/
def armBinder (w : World) (ns : Namespace) (ls : List String) (x : Surface.Name) : Bool :=
  ls.contains x.val || match ns.constructorAt [x.val] with
    | none => true
    | some k => (w.lookup k).any fun v => v.1.body matches .arr ..

def armNames (w : World) (ns : Namespace) (ls : List String) (p : Surface.Pattern) :=
  (Pattern.Expression.namesWith (armBinder w ns ls) p).reverse

/-- Resolve the local binding in the incoming namespace. -/
def localRow (ns : Namespace) :=
  Pattern.Expression.localBindingWith (fun p => (ns.constructorAt (components p)).isSome)

namespace Demand

variable {n : Nat}

/-- The absence of a key for a local must not expose an older binding. -/
abbrev Known (n : Nat) := String → Option (Ty n)

/-- Shadow all the new names. Only a projection from this row
can supply the key of a newly bound function. -/
def shadow {w ns ps p g} (names : List String) (known : Known ps.length)
    (hints : Option (Pattern.Linker.Keys.Hints w ns ps p g)) : Known ps.length :=
  fun y => if y ∈ names then (hints.bind (· y)).map Subtype.val else known y

def global (w : World) (ns : Namespace) (k : Key) : Option (Ty n) := do
  let ⟨⟨0, a⟩, _⟩ ← w.lookup k | none
  let f ← sourceScheme w ns k ⟨0, a⟩
  return f.val.subst Fin.elim0

/-- Propose a monomorphic callee or scrutinee from the lexical scope.
Curried applications drop one arrow for each preceding operand. -/
def head (w : World) (ns : Namespace) (ps ls : List String) (known : Known ps.length) :
    Nat → Surface.ExprNode → Option (Ty ps.length)
  | 0, _ => none
  | _+1, .ident p =>
    if ls.contains p.root.val then
      if p.rest.isEmpty then known p.root.val else none
    else do
      let ⟨k, _⟩ ← (ns.resolve p.root.span (components p)).toOption
      global w ns k
  | fuel+1, .paren e | fuel+1, .block e => head w ns ps ls known fuel e.val
  | fuel+1, .typed _ t => (typeKeys ns ps fuel t).map Subtype.val
  | fuel+1, .app f _ => do
    let .arr _ b ← head w ns ps ls known fuel f.val | none
    return b
  | _, _ => none

/-- An untyped inner match can project the payload of a visible
monomorphic constructor. The full resolver checks the scrutinee. -/
def input (w : World) (ns : Namespace) (ps ls : List String) :
    Nat → Surface.Pattern → Option (Ty ps.length)
  | 0, _ => none
  | fuel+1, ⟨_, .typed _ t⟩ => (typeKeys ns ps fuel t).map Subtype.val
  | fuel+1, ⟨_, .alias p _⟩ | fuel+1, ⟨_, .paren p⟩ => input w ns ps ls fuel p
  | _+1, ⟨_, .app p (_ :: qs)⟩ => do
    guard (!p.rest.isEmpty || !ls.contains p.root.val)
    let k ← ns.constructorAt (components p)
    let (_, result) ← Pattern.Linker.Keys.arrows (qs.length+1) (← global w ns k)
    return result
  | _, _ => none

def operand (x : String) : Nat → Surface.ExprNode → Bool
  | _+1, .ident p => p.root.val == x && p.rest.isEmpty
  | fuel+1, .paren e | fuel+1, .block e => operand x fuel e.val
  | _, _ => false

/-- Find direct uses of one parameter in the original expression.
A row which shadows it contributes nothing. Other new names hide
older keys even if the pattern cannot yet be specialized. -/
def uses (w : World) (ns : Namespace) (ps : List String) (x : String) :
    Nat → List String → Known ps.length → Surface.ExprNode → List (Ty ps.length)
  | 0, _, _, _ => []
  | fuel+1, ls, known, node =>
    let go := uses w ns ps x fuel
    let visit := fun (e : Surface.Expr) => go ls known e.val
    match node with
    | .app f arg =>
      let here := if operand x fuel arg.val then
        match head w ns ps ls known fuel f.val with
        | some (.arr a _) => [a]
        | _ => []
      else []
      here ++ visit f ++ visit arg
    | .cases scrut rows =>
      let item := scrut.bind fun e => head w ns ps ls known fuel e.val
      scrut.toList.flatMap visit ++ rows.flatMap fun (p, rhs) =>
        let names := armNames w ns ls p
        if names.contains x then [] else
          let g := item <|> input w ns ps ls fuel p
          let hints := (Pattern.Linker.Keys.readWith true w ns ps (armBinder w ns ls) fuel p g).toOption
          go (names ++ ls) (shadow names known hints) rhs.val
    | .lambda (p :: qs) e => go ls known (.cases none [(p, curry qs e)])
    | .letIn b e =>
      let (p, rhs) := localRow ns b
      go ls known (.cases (some rhs) [(p, e)])
    | .paren e | .block e | .typed e _ | .field e _ | .access e .. => visit e
    | .ite c t f => visit c ++ visit t ++ visit f
    | .binop l op r => go ls known (operatorApp l op r)
    | .cons h t => visit h ++ visit t
    | .tuple xs | .list xs | .set xs | .vector xs => xs.flatMap visit
    | .record base fs => base.toList.flatMap visit ++ fs.flatMap fun f => visit f.2
    | _ => []

/-- Require a witness and agreement of the original keys, including
when distinct tuple groups lower to exactly the same carrier. -/
def agree (a : Ty n) (ks : List (Ty n)) :
    Option {k : TupleShape.Key a // k.val ∈ ks ∧ ∀ u ∈ ks, u = k.val} :=
  match ks with
  | [] => none
  | k :: tail =>
    if h : TupleShape.Valid k ∧ TupleShape.lower k = a ∧ ∀ u ∈ tail, u = k then
      some ⟨⟨k, h.1, h.2.1⟩, List.mem_cons_self, fun u m => (List.mem_cons.mp m).elim id (h.2.2 u)⟩
    else none

/-- Collect uses in every row which binds its argument to a bare name. -/
def requirements (w : World) (ns : Namespace) (ps ls : List String) {Γ : Core.Ctx ps.length ls.length}
    (δ : Locals Γ) (fuel : Nat) (rows : List (Surface.Pattern × Surface.Expr)) : List (Ty ps.length) :=
  rows.flatMap fun (p, rhs) =>
    match simple p with
    | some (x, none) =>
      if armBinder w ns ls x then
        let known := fun y => if y == x.val then none
          else (ls.finIdxOf? y).bind fun i => (δ i).map Subtype.val
        uses w ns ps x.val fuel (x.val :: ls) known rhs.val
      else []
    | _ => []

/-- Only bare parameters may acquire a missing grouping at a use.
The resulting key must still pass the ordinary arm and body checks. -/
def domain (w : World) (ns : Namespace) (ps ls : List String) {Γ : Core.Ctx ps.length ls.length}
    (δ : Locals Γ) (fuel : Nat) (a : Ty ps.length) (rows : List (Surface.Pattern × Surface.Expr)) :
    Option (TupleShape.Key a) :=
  (agree a (requirements w ns ps ls δ fuel rows)).map Subtype.val

end Demand
end Silmaril.Logic.Lem.Elaboration.Shape
