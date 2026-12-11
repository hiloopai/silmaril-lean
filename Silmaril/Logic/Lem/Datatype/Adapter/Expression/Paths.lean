module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs

/-! # Lexical disambiguation of qualified record projections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Elaboration

def fieldKey (ns : Namespace) (p : Surface.Path) := ns.fieldAt (components p)

/-- A nonempty suffix is a field path. A qualified prefix can extend a
shorter prefix only when the latter is absent in the relevant namespace. -/
inductive FirstPrefix (visible : Surface.Path → Bool) :
    Surface.Path → List Surface.Name → Surface.Path → Surface.Path → Prop where
  | here {q x xs} : visible q = true → FirstPrefix visible q (x :: xs) q ⟨x, xs⟩
  | next {p x xs q r} : visible p = false →
      FirstPrefix visible {p with rest := p.rest ++ [x]} xs q r →
      FirstPrefix visible p (x :: xs) q r

theorem FirstPrefix.tokens {visible p xs q r} (h : FirstPrefix visible p xs q r) :
    (p.root :: p.rest) ++ xs = (q.root :: q.rest) ++ (r.root :: r.rest) := by
  induction h with
  | here => rfl
  | next _ _ ih => simpa using ih

theorem FirstPrefix.unique {visible p xs q r a b}
    (h : FirstPrefix visible p xs q r) (k : FirstPrefix visible p xs a b) : q = a ∧ r = b := by
  induction h <;> cases k <;> simp_all

def findPrefix (visible : Surface.Path → Bool) (p : Surface.Path) (xs : List Surface.Name) :
    Option {qr : Surface.Path × Surface.Path // FirstPrefix visible p xs qr.1 qr.2} :=
  match xs with
  | [] => none
  | x :: rest =>
    match h : visible p with
    | true => some ⟨(p, ⟨x, rest⟩), .here h⟩
    | false => do
      let ⟨qr, ok⟩ ← findPrefix visible {p with rest := p.rest ++ [x]} rest
      return ⟨qr, .next h ok⟩

def splitPath (test : Surface.Path → Bool) (p : Surface.Path) : Option (Surface.Path × Surface.Path) :=
  (findPrefix test ⟨p.root, []⟩ p.rest).map Subtype.val

def valuePrefix (ns : Namespace) (ls : List String) (q : Surface.Path) : Bool :=
  (q.rest.isEmpty && ls.contains q.root.val) || (ns.resolve q.root.span (components q)).isOk

def fieldPrefix (ns : Namespace) (q : Surface.Path) : Bool := (fieldKey ns q).isSome

inductive Projects (ns : Namespace) (ls : List String) : Surface.ExprNode → Surface.ExprNode → Prop where
  | value {p q r} : FirstPrefix (valuePrefix ns ls) ⟨p.root, []⟩ p.rest q r →
      Projects ns ls (.ident p) (.field ⟨q.root.span, .ident q⟩ r)
  | field {e p q r} : FirstPrefix (fieldPrefix ns) ⟨p.root, []⟩ p.rest q r →
      Projects ns ls (.field e p) (.field ⟨e.span, .field e q⟩ r)

def project (ns : Namespace) (ls : List String) :
    (e : Surface.ExprNode) → Option {x // Projects ns ls e x}
  | .ident p => do
    let ⟨(q, r), h⟩ ← findPrefix (valuePrefix ns ls) ⟨p.root, []⟩ p.rest
    return ⟨.field ⟨q.root.span, .ident q⟩ r, .value h⟩
  | .field e p => do
    let ⟨(q, r), h⟩ ← findPrefix (fieldPrefix ns) ⟨p.root, []⟩ p.rest
    return ⟨.field ⟨e.span, .field e q⟩ r, .field h⟩
  | _ => none

/-- No shorter visible prefix remains to be separated. -/
def Projects.Terminal (ns : Namespace) (ls : List String) (e : Surface.ExprNode) : Prop :=
  ∀ x, ¬ Projects ns ls e x

theorem FirstPrefix.found {v p xs q r} (h : FirstPrefix v p xs q r) :
    findPrefix v p xs = some ⟨(q, r), h⟩ := by
  induction h <;> unfold findPrefix <;> split <;> grind

theorem Projects.found {ns ls e x} (h : Projects ns ls e x) :
    project ns ls e = some ⟨x, h⟩ := by
  cases h <;> rename_i split <;> simp [project, split.found]

theorem Projects.terminal {ns ls e} (h : project ns ls e = none) : Projects.Terminal ns ls e :=
  fun _ step => Option.some_ne_none _ (step.found.symm.trans h)

theorem Projects.bare {ns ls p} (h : p.rest = []) : Projects.Terminal ns ls (.ident p) :=
  Projects.terminal (by cases p; cases h; rfl)

def projection (ns : Namespace) (ls : List String) (node : Surface.ExprNode) :=
  (project ns ls node).map Subtype.val

end Silmaril.Logic.Lem.Datatype.Adapter
