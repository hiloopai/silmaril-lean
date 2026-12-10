module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # Visible and exported Lem names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Components are separate even if an escaped identifier contains a dot. -/
abbrev Key := List String

def components (p : Surface.Path) : Key := p.root.val :: p.rest.map (·.val)

inductive Namespace where
  | mk (identity : Key) (values : List (String × Key)) (modules : List (String × Namespace))

namespace Namespace

def identity : Namespace → Key
  | .mk path _ _ => path

def values : Namespace → List (String × Key)
  | .mk _ vs _ => vs

def modules : Namespace → List (String × Namespace)
  | .mk _ _ ms => ms

/-- Leftmost lookup. Lem's environment union gives precedence to the second operand. -/
def overlay (before incoming : Namespace) : Namespace :=
  .mk before.identity (incoming.values ++ before.values) (incoming.modules ++ before.modules)

/-- Module paths consult only the module namespace. -/
inductive ContainsModule : Namespace → Key → Namespace → Prop where
  | here (e) : ContainsModule e [] e
  | child {e m result x xs} : e.modules.lookup x = some m →
      ContainsModule m xs result → ContainsModule e (x :: xs) result

/-- A value prefix commits resolution to a field projection. The fragment has no fields. -/
inductive Resolves : Namespace → Key → Key → Prop where
  | value {e x k} : e.values.lookup x = some k → Resolves e [x] k
  | child {e m x xs k} : e.values.lookup x = none → e.modules.lookup x = some m →
      Resolves m xs k → Resolves e (x :: xs) k

def moduleAt (e : Namespace) : (xs : Key) → Option {m // ContainsModule e xs m}
  | [] => some ⟨e, .here e⟩
  | x :: xs =>
    match h : e.modules.lookup x with
    | none => none
    | some m => do
      let ⟨v, hv⟩ ← moduleAt m xs
      return ⟨v, .child h hv⟩

def resolve (e : Namespace) (span : Surface.Span) :
    (xs : Key) → Except Surface.Diagnostic {k // Resolves e xs k}
  | [] => .error ⟨span, "empty value path"⟩
  | [x] =>
    match h : e.values.lookup x with
    | none => .error ⟨span, s!"unbound value {repr x}"⟩
    | some k => .ok ⟨k, .value h⟩
  | x :: y :: xs =>
    match hv : e.values.lookup x with
    | some _ => .error ⟨span, s!"unsupported field projection on {repr x}"⟩
    | none =>
      match hm : e.modules.lookup x with
      | none => .error ⟨span, s!"unbound module {repr x}"⟩
      | some m => do
        let ⟨v, h⟩ ← resolve m span (y :: xs)
        return ⟨v, .child hv hm h⟩

end Namespace

/-- The implicit target set excludes the explicit Lem translation target.
Only OCaml is executable in the pinned source. -/
def selected (target : Surface.Target) : Surface.Targets → Bool
  | .all => target != .lem
  | .only ts => ts.contains target
  | .except ts => target != .lem && !ts.contains target
  | .nonExec => target != .lem && target != .ocaml

def claimTargets : Surface.ClaimKind → Surface.Targets → Surface.Targets
  | .lemma, .all | .theorem, .all => .nonExec
  | _, ts => ts

end Silmaril.Logic.Lem.Elaboration
