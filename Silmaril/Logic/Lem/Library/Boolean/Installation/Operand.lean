module

public import Silmaril.Logic.Lem.Library.Adapter.Equations
public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # The original operands of Lem's Bool definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Boolean.Installation
open Core Elaboration Reconstruction.Expression

/-- Names in de Bruijn order. The unary layout uses only the first name. -/
def locals (x y : String) : Op → List String
  | .neg => [x]
  | .bin _ => [y, x]

abbrev ctx (ls : List String) : Ctx 0 ls.length := fun _ => .bool

def inputs (D : TypeModel) (δ : TyEnv 0) (x y : String) (u v : Bool) :
    (o : Op) → @Env _ _ D δ (ctx (locals x y o))
  | .neg => fun _ => u
  | .bin _ => fun i => if i.val == 0 then v else u

section
attribute [local instance] TypeModel.unit

/-- Each literal RHS is checked at its pattern's locals. The test requires
a successful match, including where the specified result is false. -/
structure Table (o : Op) (rows : Rows) where
  clauses : Clauses o
  resolved : resolver.arms [] o.input .bool literalBody rows = .ok clauses
  hits : ∀ x y, run o clauses x y = some (o.result x y)

def table? (o : Op) (rows : Rows) : Option (Table o rows) :=
  match h : resolver.arms [] o.input .bool literalBody rows with
  | .error _ => none
  | .ok cs => if ok : ∀ x y, run o cs x y = some (o.result x y) then some ⟨cs, h, ok⟩ else none

end

/-- Only the match is a new form. The scrutinee is an ordinary typed
child. The tag retains the resolved clauses in written order. -/
inductive Form : Forms [] where
  | table {o ls e rows} (a : Table o rows) :
      Form ⟨ls, ctx ls, .cases (some e) rows, .bool⟩
        (fun _ : Fin 1 => ⟨ls, ctx ls, e.val, o.input⟩)

def Table.apply (D : TypeModel) {rows} (δ : TyEnv 0) : {o : Op} → Table o rows → @Val _ D δ o.input → Bool
  | .neg, a, u => (run .neg a.clauses u false).getD false
  | .bin b, a, u => (run (.bin b) a.clauses u.1 u.2).getD false

def interpret (D : TypeModel) (δ : TyEnv 0) : Handler Form (@Site.Value [] D δ)
  | _, _, _, .table a, child => fun ρ => a.apply D δ (child 0 ρ)

variable {w : World} {ns : Namespace} {x y : String} {o : Op} {e : Surface.ExprNode}

abbrev Local (ls : List String) (p : Surface.Path) (i : Fin ls.length) :=
  p.rest = [] ∧ ls.finIdxOf? p.root.val = some i

inductive Input (x y : String) : Op → Surface.ExprNode → Type where
  | one {p} : Local [x] p 0 → Input x y .neg (.ident p)
  | two {b l r p q} : Local [y, x] p 1 → Local [y, x] q 0 →
      Input x y (.bin b) (.tuple [⟨l, .ident p⟩, ⟨r, .ident q⟩])

def input? (x y : String) : (o : Op) → (e : Surface.ExprNode) → Option (Input x y o e)
  | .neg, .ident p => if h : Local [x] p 0 then some (.one h) else none
  | .bin _, .tuple [⟨_, .ident p⟩, ⟨_, .ident q⟩] =>
    if h : Local [y, x] p 1 ∧ Local [y, x] q 0 then some (.two h.1 h.2) else none
  | _, _ => none

abbrev BodyTree (w : World) (ns : Namespace) (x y : String) (o : Op) :=
  Tree w.lookup ns [] Form (locals x y o) (ctx (locals x y o))

def Input.tree : Input x y o e → BodyTree w ns x y o e o.input
  | .one p => .var p.1 p.2
  | .two p q => .pair (.var p.1 p.2) (.var q.1 q.2)

/-- Both references of xor must resolve to the expected earlier
canonical keys, with no formal shadowing either name. -/
structure Reference (w : World) (ns : Namespace) (ls : List String) (p : Surface.Path) (o : Op) where
  sym : w.frag.Const ⟨0, o.ty⟩
  global : ls.finIdxOf? p.root.val = none
  resolves : ns.Resolves (components p) o.key
  found : w.lookup o.key = some ⟨⟨0, o.ty⟩, sym⟩

def reference? (w : World) (ns : Namespace) (ls : List String) (p : Surface.Path) (o : Op) :
    Option (Reference w ns ls p o) := do
  let .ok ⟨k, hk⟩ := ns.resolve p.root.span (components p) | none
  if ok : ls.finIdxOf? p.root.val = none ∧ k = o.key then
    match h : w.lookup o.key with
    | none => none
    | some ⟨s, c⟩ =>
      if eq : s = ⟨0, o.ty⟩ then
        some ⟨eq ▸ c, ok.1, ok.2 ▸ hk, by cases eq; exact h⟩
      else none
  else none

inductive Operand (w : World) (ns : Namespace) (x y : String) : Op → Surface.ExprNode → Type where
  | table {o u rows} : ns.symbols.constructors = [] → Input x y o u.val → Table o rows →
      Operand w ns x y o (.cases (some u) rows)
  | xor {a b c l r p q i j} :
      Reference w ns [y, x] p .neg → Reference w ns [y, x] ⟨q, []⟩ (.bin .equiv) →
      Local [y, x] i 1 → Local [y, x] j 0 →
      Operand w ns x y (.bin .xor)
        (.app ⟨a, .ident p⟩ ⟨b, .paren ⟨c, .binop ⟨l, .ident i⟩ q ⟨r, .ident j⟩⟩⟩)

def operand? (w : World) (ns : Namespace) (x y : String) :
    (o : Op) → (e : Surface.ExprNode) → Option (Operand w ns x y o e)
  | o, .cases (some u) rows => do
    if h : ns.symbols.constructors = [] then
      return .table h (← input? x y o u.val) (← table? o rows)
    else none
  | .bin .xor, .app ⟨_, .ident p⟩ ⟨_, .paren ⟨_, .binop ⟨_, .ident i⟩ q ⟨_, .ident j⟩⟩⟩ => do
    if h : Local [y, x] i 1 ∧ Local [y, x] j 0 then
      return .xor (← reference? w ns [y, x] p .neg) (← reference? w ns [y, x] ⟨q, []⟩ (.bin .equiv)) h.1 h.2
    else none
  | _, _ => none

def Operand.tree : Operand w ns x y o e → BodyTree w ns x y o e .bool
  | .table _ u a => .form (.table a) (fun _ => u.tree)
  | .xor f g i j =>
    .app (.global ⟨_, f.sym, Fin.elim0⟩ f.global f.resolves f.found)
      (.paren (.binop (.app (.app (.global ⟨_, g.sym, Fin.elim0⟩ g.global g.resolves g.found)
        (.var i.1 i.2)) (.var j.1 j.2))))

end Silmaril.Logic.Lem.Library.Boolean.Installation
