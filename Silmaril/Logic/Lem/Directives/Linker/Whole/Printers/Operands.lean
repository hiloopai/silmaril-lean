module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Template

/-! # Reconstructing the applications inside a library printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Reconstruction Expression Library

variable {t : Surface.Target} {p : Standard.Prepared t} {w : World} {ns : Namespace}

/-- Source subexpressions are checked and read in the enclosing policy,
including the dictionaries in force at the original cut. -/
structure Reader (p : Standard.Prepared t) (w : World) (ns : Namespace) where
  sets : Sugar.Sets.Realizes w.types
  go : Bodies w ns
  read : ∀ ps, Read.Reader w ns (Read.Combined.Guarded.code p w ns ps) (Read.Combined.Guarded.ready p w ns ps)

variable (r : Reader p w ns) (ps ls : List String) (Γ : Ctx ps.length ls.length)

abbrev Inferred (e : Surface.Expr) := Σ a, Template p w ns ps ls Γ e.val a

def source? (e : Surface.Expr) (hint : Option (Ty ps.length)) :
    Option (Inferred (p := p) (w := w) (ns := ns) ps ls Γ e) := do
  let .ok ⟨a, u⟩ := r.go ps ls Γ e hint | none
  let q ← r.read ps ls Γ e.val u.term
  return ⟨a, [], q.tree.mapForms Form.source⟩

def setElement? {n} : Ty n → Option (Ty n)
  | .named ⟨[], "set", 1, 0⟩ _ args => some (args 0)
  | _ => none

/-- Intermediate types for nested native applications. These are
requests at a specific instance, never definitions of the tokens. -/
def intermediate {n} : String → Ty n → Option (Ty n)
  | "ABS", a | "abs", a => some a
  | "int", _ => some Scalar.integer
  | "quotient_of", _ => some (.prod Scalar.integer Scalar.integer)
  | "set", .list a => some (Collections.set a)
  | "SET_TO_LIST", ty => (setElement? ty).map Ty.list
  | "reln_to_rel", ty => match setElement? ty with
    | some (.prod a b) => some (.arr a (.arr b .bool))
    | _ => none
  | "LemExtraDefs.map_to_set", .named ⟨["Map"], "map", 2, 0⟩ _ args =>
    some (Collections.set (.prod (args 0) (args 1)))
  | _, _ => none

def expect {e : Surface.Expr} (a : Ty ps.length) (u : Inferred (p := p) (w := w) (ns := ns) ps ls Γ e) :
    Option (Template p w ns ps ls Γ e.val a) :=
  if h : u.1 = a then some (h ▸ u.2) else none

def operand? : Nat → (e : Surface.Expr) → Option (Ty ps.length) →
    Option (Inferred (p := p) (w := w) (ns := ns) ps ls Γ e)
  | 0, _, _ => none
  | _ + 1, ⟨_, .backend token⟩, some a => some ⟨a, .token token a⟩
  | k + 1, ⟨_, .paren x⟩, hint => do
    let ⟨a, b⟩ ← operand? k x hint
    return ⟨a, b.needs, .paren b.tree⟩
  | k + 1, ⟨_, .typed x ⟨l, .backend "itself" [⟨m, .var name⟩]⟩⟩, _ =>
    match bound : ps.finIdxOf? name with
    | none => none
    | some i => do
      let a := Word.itself (.param i)
      let b ← expect ps ls Γ a (← operand? k x (some a))
      return ⟨a, b.needs, .form (.itself (l := l) (m := m) bound) fun _ => b.tree⟩
  | k + 1, ⟨_, .quant u [.set ⟨l, .app ⟨x, []⟩ []⟩ range] body⟩, _ =>
    if ok : ns.constructorAt [x.val] = none ∧ x.val ∉ ls then do
      let dom ← operand? k range none
      let some a := setElement? dom.1 | none
      let set ← expect _ _ _ (Sugar.Sets.ty a) dom
      let pred ← source? r ps (x.val :: ls) (Γ.push a) body (some .bool)
      let test ← expect _ _ _ .bool pred
      return ⟨.bool, Template.restricted (u := u) (l := l) ok.1 ok.2 r.sets set test⟩
    else none
  | k + 1, ⟨_, .typed x ty⟩, _ => do
    let .ok ⟨a, h⟩ := lowerTypeIn ns ps (Read.typeDepth ty.val + 1) ty | none
    let b ← expect ps ls Γ a (← operand? k x (some a))
    return ⟨a, b.needs, .typed h b.tree⟩
  | k + 1, ⟨_, .tuple [x, y]⟩, _ => do
    let ⟨a, u⟩ ← operand? k x none
    let ⟨b, v⟩ ← operand? k y none
    return ⟨.prod a b, u.pair v⟩
  | k + 1, ⟨l, .app f x⟩, hint =>
    (do
      let arg := match f.val, x.val, hint with
        | .backend "FUPDATE_LIST", .backend "FEMPTY", some (.arr (.list (.prod key val)) _) =>
          some (Collections.mapTy key val)
        | _, _, _ => none
      let ⟨a, u⟩ ← operand? k x arg
      let some b := hint <|> (match f.val with | .backend text => intermediate text a | _ => none) | none
      let v ← expect ps ls Γ (.arr a b) (← operand? k f (some (.arr a b)))
      return ⟨b, v.app u⟩) <|> source? r ps ls Γ ⟨l, .app f x⟩ hint
  | _ + 1, e, hint => source? r ps ls Γ e hint

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
