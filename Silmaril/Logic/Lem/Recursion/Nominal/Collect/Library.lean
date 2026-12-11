module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Thms

/-! # Interpreting a collector using the actual polymorphic List exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Core Elaboration Library.Lists
open Mapping (mapTy flatTy)

structure Symbols (v : Elaboration.Frame) where
  map : v.frag.Const ⟨2, mapTy⟩
  concat : v.frag.Const ⟨1, flatTy⟩
  append : v.frag.Const ⟨1, Inline.Literal.ty⟩
  mapped : v.lookup ["List", "map"] = some ⟨_, map⟩
  flattened : v.lookup ["List", "concat"] = some ⟨_, concat⟩
  appended : v.lookup ["List", "++"] = some ⟨_, append⟩

variable {v : Elaboration.Frame}

def env₂ (a b : HOL.Pointed) : TyEnv 2 := Fin.cases a (fun _ => b)

/-- The equation on each field instantiates these symbols at its carriers. -/
def Symbols.ops (u : Symbols v) : Operations :=
  ⟨fun a b => v.runtime _ u.map (env₂ a b),
   fun a => v.runtime _ u.concat (fun _ => a),
   fun a => v.runtime _ u.append (fun _ => a)⟩

theorem Operations.eq_of {u v : Operations} (m : u.map = v.map) (c : u.concat = v.concat)
    (a : u.append = v.append) : u = v := by cases u; cases v; cases m; cases c; cases a; rfl

abbrev Checked (v : Elaboration.Frame) := {u : Symbols v // u.ops = standard}

def library? (w : World) (on : w.rules.isSome) : Option (Checked w.frame) := do
  let ap ← Inline.Check.binary? w.symbolEq on .append
  let co ← Mapping.concat? w on ap
  let m ← Mapping.map? w on
  let u : Symbols w.frame := ⟨m.val.sym, co.val.sym, ap.val.sym, m.val.found, co.val.found, ap.val.found⟩
  return ⟨u, Operations.eq_of
    (funext fun a => funext fun b => m.property (env₂ a b))
    (funext fun a => co.property (fun _ => a)) (funext fun a => ap.property (fun _ => a))⟩

/-- Require the declared constructors at the allocated schemes, not just
matching unqualified spellings. -/
def Variant.imported (a : Variant) (v : Elaboration.Frame) : Prop :=
  ∀ c : a.tag, (v.lookup (a.path ++ [a.names.get c])).map Sigma.fst = some ⟨0, a.group.ctorTy Fin.elim0 Variant.root c⟩

instance (a : Variant) (v : Elaboration.Frame) : Decidable (a.imported v) := by
  unfold Variant.imported
  infer_instance

/-- Independent constructor equations for the actual named function, not
an equality with a proposed implementation. -/
structure Exports (v : Elaboration.Frame) (k : Elaboration.Key) (p : Program) where
  h : p.variant.group.Realizes v.types
  fn : v.frag.Const p.scheme
  found : v.lookup k = some ⟨_, fn⟩
  library : Checked v
  equations : ∀ δ, letI := v.types; p.Equations δ h library.val.ops (v.runtime _ fn δ)

variable {p : Program} {k : Elaboration.Key}

theorem Exports.unique (u : Exports v k p) (δ : TyEnv 0) : v.runtime _ u.fn δ = p.run (I := v.types) δ u.h :=
  letI := v.types
  p.unique δ u.h _ (u.library.property ▸ u.equations δ)

theorem Exports.on_children (u : Exports v k p) (δ : TyEnv 0) (c : p.variant.tag)
    (xs : Inputs (I := v.types) δ p.variant c) (g : @Val _ v.types δ p.type)
    (same : ∀ y ∈ (p.clauses c).children (I := v.types) δ xs, v.runtime _ u.fn δ y = g y) :
    v.runtime _ u.fn δ (u.h.make Fin.elim0 δ Variant.root c xs) = (p.clauses c).eval (I := v.types) δ xs u.library.val.ops g := by
  let _ := v.types
  refine (u.equations δ c xs).trans ?_
  rw [u.library.property]
  exact (p.clauses c).local_on δ xs _ _ same

end Silmaril.Logic.Lem.Recursion.Nominal.Collect
