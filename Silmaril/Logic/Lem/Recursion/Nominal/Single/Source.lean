module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Adapter
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # The original operand of a single nominal fold

These are closed match grammars. Each layout contains a derivation of
its own Site, including every pattern, binder and expression in every
arm. None of the rules accepts an opaque Core body for an arm.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single
open Core Elaboration Reconstruction.Expression
open Reconstruction.Whole (operands Context)

variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
  {d : Surface.DeclNode} {w : World}

/-- Local names of the input and (only for traversal) the forwarded
argument. The layout independently checks the annotated input binder. -/
inductive Parameters (ns : Namespace) : Surface.DeclNode → String → Option String → Prop where
  | one {ts f a result l e rows parent} : Traversal.localName e = some parent →
      Parameters ns (.value (.recursive ts [⟨.function f [a], result, ⟨l, .cases (some e) rows⟩⟩])) parent none
  | two {ts f a b l e rows parent arg} : Traversal.localName e = some parent → Traversal.binder ns b = some arg →
      Parameters ns (.value (.recursive ts [⟨.function f [a, b], none, ⟨l, .cases (some e) rows⟩⟩])) parent (some arg)

theorem collect_names (u : Collect.Layout P t s d) : ∃ x, Parameters s.visible d x none := by
  obtain ⟨p, k, site, _⟩ := u
  cases site; exact ⟨_, .one (by assumption)⟩

theorem predicate_names (u : Predicate.Layout P t s d) : ∃ x, Parameters s.visible d x none := by
  obtain ⟨p, k, site, _⟩ := u
  cases site; exact ⟨_, .one (by assumption)⟩

theorem traversal_names (u : Traversal.Layout P s d t) : ∃ x y, Parameters s.visible d x (some y) := by
  obtain ⟨p, k, site, _⟩ := u
  cases site; exact ⟨_, _, .two (by assumption) (by assumption)⟩

/-- Each imported operation and earlier predicate is looked up in the
world before installation. The recursive name is a local. -/
inductive Matrix (P : Datatype.Adapter.Prepared) (t : Surface.Target) (w : World) (s : Scope)
    (d : Surface.DeclNode) where
  | collect (u : Collect.Layout P t s d) (x : String) (binds : Parameters s.visible d x none)
      (h : u.program.variant.group.Realizes w.types) (ctors : u.program.variant.imported w.frame)
      (lib : Collect.Checked w.frame)
  | predicate (u : Predicate.Layout P t s d) (x : String) (binds : Parameters s.visible d x none)
      (h : u.program.subject.group.Realizes w.types) (ctors : u.program.subject.imported w.frame)
      (lib : Predicate.Checked w.frame) (prior : Predicate.Argument w.frame u.program.prior)
  | traversal (u : Traversal.Layout P s d t) (x y : String) (binds : Parameters s.visible d x (some y))
      (h : u.tree.group.Realizes w.types) (ctors : Traversal.Imports w.frame u.tree)
      (lib : Traversal.All.Resolved w)

namespace Matrix
variable (m : Matrix P t w s d)

include m in
theorem count : (operands d).length = 1 := by
  have len {x ys} (h : Parameters s.visible d x ys) : (operands d).length = 1 := by cases h <;> rfl
  cases m <;> apply len <;> assumption

def publication : Publication :=
  match m with
  | .collect u .. => u.publication
  | .predicate u .. => u.publication
  | .traversal u .. => u.publication

def name : String :=
  match m with
  | .collect u .. => u.name
  | .predicate u .. => u.name
  | .traversal u .. => u.name

def type : Ty 0 :=
  match m with
  | .collect u .. => u.program.type
  | .predicate u .. => u.program.type
  | .traversal u .. => u.tree.type

abbrev scheme : Scheme := ⟨0, m.type⟩

def locals : List String :=
  match m with
  | .collect u x .. => [x, u.name]
  | .predicate u x .. => [x, u.name]
  | .traversal u x y .. => [x, u.name, y]

def ctx : Ctx 0 m.locals.length :=
  match m with
  | .collect u .. => Fin.cases u.program.variant.self (Fin.cases u.program.type Fin.elim0)
  | .predicate u .. => Fin.cases u.program.subject.self (Fin.cases u.program.type Fin.elim0)
  | .traversal u .. => Fin.cases u.tree.self (Fin.cases u.tree.type (Fin.cases u.tree.arg Fin.elim0))

def result : Ty 0 :=
  match m with
  | .collect u .. => u.program.item.list
  | .predicate .. | .traversal .. => .bool

/-- Only the exact match whose *whole* clause grammar the layout
certifies. The index has cardinality one, including for two inputs. -/
inductive Form (m : Matrix P t w s d) : Site [] → {n : Nat} → (Fin n → Site []) → Type 1 where
  | matchBody (i : Fin (operands d).length) :
      Form m ⟨m.locals, m.ctx, ((operands d).get i).val, m.result⟩ Fin.elim0

def context : Context := ⟨[], m.locals, m.ctx, m.result, m.Form⟩

def tree (i : Fin (operands d).length) : m.context.Tree w s.visible ((operands d).get i).val :=
  .form (.matchBody i) (fun j => j.elim0)

end Matrix
end Silmaril.Logic.Lem.Recursion.Nominal.Single
