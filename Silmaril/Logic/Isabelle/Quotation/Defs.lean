module

public meta import Lean.Elab.Macro

/-! # Isabelle inner syntax

A backend receives the expansions of the immediate children and the types
of binders. It chooses the representation of types and the Lean code to
emit. No object theory or interpretation is imported here.
-/

namespace Silmaril.Logic.Isabelle.Quotation

public meta section

open Lean

declare_syntax_cat isaType
syntax:max ident : isaType
syntax:max "#" num : isaType
syntax:max "‹" term ", " term "›" : isaType
syntax:max "(" isaType ")" : isaType
syntax:20 isaType:21 " ⇒ " isaType:20 : isaType

syntax isaBinder := ident+ " :: " isaType
syntax isaFree := ident " :: " isaType " := " term:max

-- Register the new symbols without reserving the words PROP and Trueprop in Lean.
syntax isaBigAll := "⋀ "
syntax isaPremises := "⟦"

declare_syntax_cat isaExpr (behavior := symbol)
syntax:max ident : isaExpr
syntax:max "(" isaExpr ")" : isaExpr
syntax:max "‹" term "›" : isaExpr
syntax:max &"PROP" num : isaExpr
syntax:max &"PROP" "‹" term "›" : isaExpr
syntax:100 isaExpr:100 ppSpace isaExpr:101 : isaExpr
syntax:50 isaExpr:50 " = " isaExpr:51 : isaExpr
syntax:40 "¬ " isaExpr:40 : isaExpr
syntax:35 isaExpr:36 " ∧ " isaExpr:35 : isaExpr
syntax:30 isaExpr:31 " ∨ " isaExpr:30 : isaExpr
syntax:25 isaExpr:26 " ⟶ " isaExpr:25 : isaExpr
syntax:25 isaExpr:26 " ⟷ " isaExpr:25 : isaExpr
syntax:10 "∀ " isaBinder+ ". " isaExpr:10 : isaExpr
syntax:10 "∃ " isaBinder+ ". " isaExpr:10 : isaExpr
syntax:10 "if " isaExpr " then " isaExpr " else " isaExpr:10 : isaExpr
syntax:5 &"Trueprop" isaExpr:5 : isaExpr
syntax:3 "λ " isaBinder+ ". " isaExpr:3 : isaExpr
syntax:2 isaExpr:3 " ≡ " isaExpr:3 : isaExpr
syntax:1 isaExpr:2 " ⟹ " isaExpr:1 : isaExpr
syntax:0 isaBigAll isaBinder+ ". " isaExpr:0 : isaExpr

/-- Extensions can desugar at any depth before name resolution. -/
macro:50 l:isaExpr:51 " ≠ " r:isaExpr:51 : isaExpr => `(isaExpr| ¬ ($l = $r))

macro:1 isaPremises ps:sepBy1(isaExpr, ";") "⟧" " ⟹ " q:isaExpr:1 : isaExpr => do
  let mut result := q
  for p in ps.getElems.reverse do
    result ← `(isaExpr| $p ⟹ $result)
  return result

syntax isaInput := term:max (", " term:max)? ("; " isaFree,+)? " | " isaExpr

inductive Layer where
  | object | pure

inductive Binary where
  | app | equal | conj | disj | imp | iff | metaEq | propEq | metaImp

inductive Binder where
  | lam | all | ex | metaAll

/-- The expansion interface. `α` is backend-specific information about a type.
`weaken` crosses one quoted binder on the way from the ambient splice context.
`finish` receives every free declaration, including shadowed ones. -/
structure Backend (α : Type) where
  typeName : Ident → MacroM α
  typeVar : Nat → MacroM α
  typeSplice : Term → Term → MacroM α
  arrow : α → α → MacroM α
  atom : Ident → MacroM Term
  bound : Nat → α → MacroM Term
  free : Term → α → MacroM Term
  param : Nat → MacroM Term
  weaken : Layer → α → Term → MacroM Term
  judge : Term → MacroM Term
  neg : Term → MacroM Term
  ite : Term → Term → Term → MacroM Term
  binary : Binary → Term → Term → MacroM Term
  bind : Binder → α → Term → MacroM Term
  finish : List (Term × α) → Layer → Term → MacroM Term

variable {α : Type}

local instance : Nonempty (MacroM α) := ⟨Macro.throwUnsupported⟩

private def desugar (s : Syntax) : MacroM Syntax := do
  let some t ← Macro.expandMacro? s | Macro.throwErrorAt s "unsupported Isabelle syntax"
  return t

partial def expandType (b : Backend α) (t : TSyntax `isaType) : MacroM α :=
  withRef t <| Macro.withIncRecDepth t do
    match t with
    | `(isaType| $x:ident) => b.typeName x
    | `(isaType| #$n:num) => b.typeVar n.getNat
    | `(isaType| ‹$A:term, $wf:term›) => b.typeSplice A wf
    | `(isaType| ($A)) => expandType b A
    | `(isaType| $A ⇒ $B) => b.arrow (← expandType b A) (← expandType b B)
    | _ => expandType b ⟨← desugar t⟩

private structure Context (α : Type) where
  bound : List (Name × α) := []
  free : List (Name × Term × α) := []

private structure Result where
  layer : Layer
  code : Term

private def Result.object (r : Result) : MacroM Term :=
  match r.layer with
  | .object => pure r.code
  | .pure => Macro.throwError "expected an object term, got a Pure proposition"

private def Result.judgment (r : Result) (b : Backend α) : MacroM Term :=
  match r.layer with
  | .object => b.judge r.code
  | .pure => pure r.code

private def splice (b : Backend α) (ctx : Context α) (layer : Layer) (t : Term) :
    MacroM Result := do
  let code ← ctx.bound.foldrM (fun (_, A) q => b.weaken layer A q) t
  return ⟨layer, code⟩

private partial def lower (b : Backend α) (ctx : Context α) (t : TSyntax `isaExpr) :
    MacroM Result := withRef t <| Macro.withIncRecDepth t do
  let go := lower b ctx
  let obj := fun x => do (← go x).object
  let objBin := fun op x y => do
    return Result.mk .object (← b.binary op (← obj x) (← obj y))
  let binders := fun (op : Binder) (bs : TSyntaxArray ``isaBinder) body => do
    let mut locals := []
    for group in bs do
      let `(isaBinder| $xs:ident* :: $ty) := group | Macro.throwUnsupported
      let A ← expandType b ty
      for x in xs do
        locals := (x.getId, A) :: locals
    let r ← lower b {ctx with bound := locals ++ ctx.bound} body
    let (layer, code) ← match op with
      | .metaAll => pure (Layer.pure, ← r.judgment b)
      | _ => pure (Layer.object, ← r.object)
    return Result.mk layer (← locals.foldlM (fun q (_, A) => b.bind op A q) code)
  match t with
  | `(isaExpr| $x:ident) =>
    for (name, A) in ctx.bound, i in [:ctx.bound.length] do
      if name == x.getId then return ⟨.object, ← b.bound i A⟩
    for (name, n, A) in ctx.free do
      if name == x.getId then return ⟨.object, ← b.free n A⟩
    return ⟨.object, ← b.atom x⟩
  | `(isaExpr| ($x)) => go x
  | `(isaExpr| ‹$q:term›) => splice b ctx .object q
  | `(isaExpr| PROP ‹$q:term›) => splice b ctx .pure q
  | `(isaExpr| PROP $n:num) => return ⟨.pure, ← b.param n.getNat⟩
  | `(isaExpr| Trueprop $x) => return ⟨.pure, ← b.judge (← obj x)⟩
  | `(isaExpr| ¬ $x) => return ⟨.object, ← b.neg (← obj x)⟩
  | `(isaExpr| if $p then $x else $y) =>
    return ⟨.object, ← b.ite (← obj p) (← obj x) (← obj y)⟩
  | `(isaExpr| $f:isaExpr $x:isaExpr) => objBin .app f x
  | `(isaExpr| $x = $y) => objBin .equal x y
  | `(isaExpr| $x ∧ $y) => objBin .conj x y
  | `(isaExpr| $x ∨ $y) => objBin .disj x y
  | `(isaExpr| $x ⟶ $y) => objBin .imp x y
  | `(isaExpr| $x ⟷ $y) => objBin .iff x y
  | `(isaExpr| $x ⟹ $y) =>
    return ⟨.pure, ← b.binary .metaImp (← (← go x).judgment b) (← (← go y).judgment b)⟩
  | `(isaExpr| $x ≡ $y) =>
    let l ← go x
    let r ← go y
    let op ← match l.layer, r.layer with
      | .object, .object => pure Binary.metaEq
      | .pure, .pure => pure Binary.propEq
      | _, _ => Macro.throwError "both sides of ≡ must be object terms or both Pure propositions"
    return ⟨.pure, ← b.binary op l.code r.code⟩
  | `(isaExpr| λ $bs:isaBinder*. $p) => binders .lam bs p
  | `(isaExpr| ∀ $bs:isaBinder*. $p) => binders .all bs p
  | `(isaExpr| ∃ $bs:isaBinder*. $p) => binders .ex bs p
  | `(isaExpr| ⋀ $bs:isaBinder*. $p) => binders .metaAll bs p
  | _ => go ⟨← desugar t⟩

/-- Resolve scoped names, then emit one backend result. The first two
arguments of the backend factory are the signature and ambient context. -/
def expand (backend : Term → Term → Backend α) (input : TSyntax ``isaInput) : MacroM Term := do
  let `(isaInput| $S:term $[, $Γ:term]? $[; $decls:isaFree,*]? | $t) := input
    | Macro.throwUnsupported
  let b := backend S (Γ.getD (← `([])))
  let mut ctx : Context α := {}
  if let some ds := decls then
    for d in ds.getElems do
      let `(isaFree| $x:ident :: $ty := $n:term) := d | Macro.throwUnsupported
      if ctx.free.any (·.1 == x.getId) then Macro.throwErrorAt x "duplicate free name"
      ctx := {ctx with free := (x.getId, n, ← expandType b ty) :: ctx.free}
  let r ← lower b ctx t
  b.finish (ctx.free.map Prod.snd) r.layer r.code

end
end Silmaril.Logic.Isabelle.Quotation
