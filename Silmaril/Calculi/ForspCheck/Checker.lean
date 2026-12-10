module

public import Silmaril.Calculi.ForspCheck.Defs

/-! # Executable Forsp elaboration and erasure checking -/

@[expose] public section
namespace Silmaril.Calculi.ForspCheck

open Forsp.Reference
open ForspTyped

deriving instance DecidableEq for Ty, Shape

namespace Elab

variable {Γ Δ : Ctx} {s t : Shape}

def pack (p : Code Γ s Δ t) : Block Γ s := ⟨Δ, t, p⟩

/-- Resolve the first binding before checking its type. -/
def find (x : String) : (Γ : Ctx) → Option (Σ a, Ref Γ x a)
  | [] => none
  | (y, a) :: Γ =>
    if h : x = y then some ⟨a, by subst x; exact .here⟩
    else (find x Γ).map fun ⟨b, r⟩ => ⟨b, .there h r⟩

def invoke (path : Path) (s : Shape) {x : String} :
    (a : Ty) → Ref Γ x a → Except Error (Block Γ s)
  | .fn i _, r =>
    if h : s = i then .ok (by subst s; exact pack (.call r))
    else .error (.callShape path x i s)
  | a, r =>
    if h : a.passive then .ok (pack (.word r h)) else .error (.badStack path x s)

/-- The two alternatives of cswap must have the same type. -/
def primitive (path : Path) (Γ : Ctx) (x : String) (s : Shape) :
    Except Error (Block Γ s) :=
  match x, s with
  | "-", .cons .num (.cons .num _) => .ok (pack (.op .sub))
  | "*", .cons .num (.cons .num _) => .ok (pack (.op .mul))
  | "nand", .cons .num (.cons .num _) => .ok (pack (.op .nand))
  | "<<", .cons .num (.cons .num _) => .ok (pack (.op .lsh))
  | ">>", .cons .num (.cons .num _) => .ok (pack (.op .rsh))
  | "eq", .cons .num (.cons .num _) => .ok (pack (.op .eq))
  | "cons", .cons _ (.cons _ _) => .ok (pack (.op .cons))
  | "car", .cons (.pair ..) _ => .ok (pack (.op .car))
  | "cdr", .cons (.pair ..) _ => .ok (pack (.op .cdr))
  | "cswap", .cons .bool (.cons a (.cons b rest)) =>
    if h : a = b then .ok (by subst b; exact pack (.op .cswap))
    else .error (.badStack path x (.cons .bool (.cons a (.cons b rest))))
  | _, _ => .error (.badStack path x s)

def word (path : Path) (Γ : Ctx) (s : Shape) (x : String) : Except Error (Block Γ s) :=
  if x ∈ reserved then primitive path Γ x s else
  match find x Γ with
  | some ⟨a, r⟩ => invoke path s a r
  | none => .error (.unknownName path x)

def fetch (path : Path) (Γ : Ctx) (s : Shape) (x : String) : Except Error (Block Γ s) :=
  match find x Γ with
  | some ⟨_, r⟩ => .ok (pack (.get r))
  | none => .error (.unknownName path x)

def bindName (path : Path) (Γ : Ctx) (s : Shape) (x : String) : Except Error (Block Γ s) :=
  if h : x ∉ reserved then
    match s with
    | .cons _ _ => .ok (pack (.bind x h))
    | .nil => .error (.badStack path "pop" .nil)
  else .error (.reservedName path x)

/-- Inside data trees, bare symbols and nil default to atom and nil. -/
def literal : Value → Option Ty → Option (Σ a, Literal a)
  | .nil, some .bool => some ⟨_, .bool false⟩
  | .nil, none | .nil, some .nil => some ⟨_, .nil⟩
  | .sym "t", some .bool => some ⟨_, .bool true⟩
  | .sym x, none | .sym x, some .atom => some ⟨_, .atom x⟩
  | .data n, none | .data n, some .num => some ⟨_, .num n⟩
  | .pair l r _, hint => do
    let (hl, hr) ← match hint with
      | none => some (none, none)
      | some (.pair a b) => some (some a, some b)
      | _ => none
    let ⟨_, left⟩ ← literal l hl
    let ⟨_, right⟩ ← literal r hr
    return ⟨_, .pair left right⟩
  | _, _ => none
termination_by structural v _ => v

/-- Top-level quoted t and nil default to Booleans. -/
def quote (path : Path) (Γ : Ctx) (s : Shape) (v : Value) (hint : Option Hint) :
    Except Error (Block Γ s) := do
  let ty ← match hint with
    | some (.literal a) => pure (some a)
    | some (.thunk _) => throw (.badHint path)
    | none => pure (match v with | .nil | .sym "t" => some Ty.bool | _ => none)
  match literal v ty with
  | some ⟨_, l⟩ => return pack (.quote l)
  | none => throw (.badLiteral path)

abbrev M := StateT Hints (Except Error)

/-- Remove one occurrence. Duplicates remain unused and fail the final check. -/
def takeHint (path : Path) : Hints → Option Hint × Hints
  | [] => (none, [])
  | (p, h) :: hs =>
    if p = path then (some h, hs)
    else
      let (found, rest) := takeHint path hs
      (found, (p, h) :: rest)

def thenCheck (first : M (Block Γ s)) (next : (Δ : Ctx) → (t : Shape) → M (Block Δ t)) :
    M (Block Γ s) := do
  let f ← first
  let g ← next f.bindings f.shape
  return pack (f.code.seq g.code)

/-- Greedily recognize binding and fetching after macro expansion. All
other quotes consume exactly one object. Thunk outputs are synthesized. -/
def block (body : Value) (parent : Path) (n : Nat) (Γ : Ctx) (s : Shape) : M (Block Γ s) :=
  let path := parent ++ [n]
  match body with
  | .nil => pure (pack .skip)
  | .pair (.sym "quote") (.pair (.sym key) (.pair (.sym "pop") rest _) _) _ =>
    thenCheck (liftM (bindName path Γ s key)) (block rest parent (n + 1))
  | .pair (.sym "quote") (.pair (.sym key) (.pair (.sym "push") rest _) _) _ =>
    thenCheck (liftM (fetch path Γ s key)) (block rest parent (n + 1))
  | .pair (.sym "quote") (.pair datum rest _) _ => do
    let hint ← modifyGet (takeHint path)
    thenCheck (liftM (quote path Γ s datum hint)) (block rest parent (n + 1))
  | .pair (.sym "quote") .nil _ => throw (.missingQuote path)
  | .pair (.sym "quote") _ _ => throw (.improperCode path)
  | .pair (.sym x) rest _ =>
    thenCheck (liftM (word path Γ s x)) (block rest parent (n + 1))
  | .pair (.data k) rest _ =>
    thenCheck (pure (pack (.num k))) (block rest parent (n + 1))
  | .pair cmd rest _ => do
    unless cmd.isSpine do throw (.improperCode path)
    let i ← match ← modifyGet (takeHint path) with
      | none => pure Shape.nil
      | some (.thunk i) => pure i
      | some (.literal _) => throw (.badHint path)
    let f ← block cmd path 0 Γ i
    thenCheck (pure (pack (.thunk f.code))) (block rest parent (n + 1))
  | _ => throw (.improperCode path)
termination_by structural body

/-- Validate the candidate independently against the raw object, including
numbers, names, macro operands, and entire quoted and thunked subtrees. -/
def validate : (a b : Value) → Option (PLift (Relabel a b))
  | .nil, .nil => some ⟨.nil⟩
  | .sym x, .sym y => if h : x = y then some ⟨h ▸ .sym⟩ else none
  | .data x, .data y => if h : x = y then some ⟨h ▸ .data⟩ else none
  | .pair l r _, .pair l' r' _ => do
    let hl ← validate l l'
    let hr ← validate r r'
    return ⟨.pair hl.down hr.down⟩
  | _, _ => none
termination_by structural a _ => a

end Elab

/-- Check a reference object under explicit lexical and whole-stack
assumptions. The defaults describe a closed program. -/
def checkObject (body : Value) (hints : Hints := []) (Γ : Ctx := []) (s : Shape := .nil) :
    Except Error (Checked Γ s body) := do
  if let some (x, _) := Γ.find? (fun (x, _) => reserved.contains x) then
    throw (.reservedName [] x)
  let (b, unused) ← Elab.block body [] 0 Γ s hints
  if let (path, _) :: _ := unused then throw (.unusedHint path)
  let some h := Elab.validate b.code.erase body | throw .erasureMismatch
  return ⟨b, h.down⟩

/-- Check the exact first object of the reference stream. All other
objects remain input, as in `ForspSyntax.runFile`. -/
def checkFile (text : String) (hints : Hints := []) (macros : ForspSyntax.Macros := .full) :
    Except Error (CheckedFile text macros) :=
  match h : ForspSyntax.readText { macros } ForspSyntax.reference text with
  | .error e => .error (.read e)
  | .ok [] => .error (.read .emptyProgram)
  | .ok (body :: input) =>
    (checkObject body hints).map (fun p => ⟨body, input, h, p⟩)

/-- Printable output shape or diagnostic for interactive use. -/
def fileShape (text : String) (hints : Hints := []) (macros : ForspSyntax.Macros := .full) :
    Except Error Shape :=
  (checkFile text hints macros).map fun c => c.program.shape

/-- Obtain the proof-carrying result for concrete programs whose acceptance
reduces in Lean. For dynamic inputs, pattern-match on `checkFile`. -/
def certificate (text : String) (hints : Hints := []) (macros : ForspSyntax.Macros := .full)
    (h : (checkFile text hints macros).toOption.isSome := by rfl) : CheckedFile text macros :=
  (checkFile text hints macros).toOption.get h

end Silmaril.Calculi.ForspCheck
