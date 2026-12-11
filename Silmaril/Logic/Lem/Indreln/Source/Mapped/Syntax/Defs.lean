module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Thms

/-! # Typed operands of a recursive call under List.map and List.all -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core Reconstruction.Expression
open Elaboration (World)

variable {w : World} {m : Nat} {σ : Signature 0 m} {c : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}

abbrev Meaning (c : Context w [] σ) := Syntax.Meaning (T := w.types) c Fin.elim0

def runtimeMeaning (c : Context w [] σ) : Meaning c :=
  letI := w.types
  Installed.interpret (ns := c.visible) (ps := []) w.runtime Fin.elim0

abbrev Laws (h : Meaning c) := Syntax.Laws (c := c) w.runtime Fin.elim0 h

namespace Each

variable (u : Each c ls Γ e)

/-- The enclosing node retains the two applications, their identity test
and the original callback. The first child is its input list. Each
remaining child closes one original operand under that very pattern. -/
def sites : Fin ((σ u.rel).arity + 1) → Site [] :=
  Fin.cases ⟨ls, Γ, u.src.rows.val, u.elem.list⟩ fun j =>
    ⟨ls, Γ, .lambda [u.src.pat] (u.args.get (j.cast u.arity.symm)), u.elem.arr ((σ u.rel).types j)⟩

def operandsAt : (j : Fin ((σ u.rel).arity + 1)) → Site.Code w.frag (u.sites j) :=
  Fin.cases u.rows u.project

/-- Exact intrinsic derivations of the checked list and projections. -/
structure Reading where
  operand : ∀ j, let q := u.sites j; Syntax.Operand c q.locals q.ctx c.blocked q.node q.type
  emits : ∀ j, (operand j).tree.emit Installed.code = u.operandsAt j

/-- Instantiate every row, in order, with values computed by the
children of a typed expression. Repeated rows give repeated facts. -/
def children (vs : ∀ j, @Site.Value [] w.types Fin.elim0 (u.sites j))
    (ρ : @Env 0 _ w.types Fin.elim0 Γ) : List (Fact w.types σ Fin.elim0) :=
  List.map (fun y => ⟨u.rel, fun i => vs i.succ ρ y⟩) (vs 0 ρ)

def Reading.facts {u : Each c ls Γ e} (a : u.Reading)
    (h : Meaning c)
    (ρ : @Env 0 _ w.types Fin.elim0 Γ) : List (Fact w.types σ Fin.elim0) :=
  letI := w.types
  u.children (fun j => (a.operand j).tree.denote w.runtime Fin.elim0 h) ρ

theorem operand_links (j : Fin ((σ u.rel).arity + 1)) :
    let q := u.sites j
    ExpressionLinks w c.visible c.blocked (List.ofFn c.names) [] q.locals c.noModes q.ctx q.node (u.operandsAt j) := by
  induction j using Fin.cases with
  | zero => exact u.rowSource
  | succ j => exact u.operands j

noncomputable def read : u.Reading :=
  ⟨fun j => (Syntax.operand_iff.mp (u.operand_links j)).choose,
   fun j => (Syntax.operand_iff.mp (u.operand_links j)).choose_spec⟩

end Each

/-- Only the checked positive, saturated callback is an extra form.
The recursive member need not be a global in the preceding world. -/
inductive Traversal (c : Context w [] σ) : Forms [] where
  | rows {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}
      (L : Library w c.visible) (u : Each c ls Γ e) : Traversal c ⟨ls, Γ, e, .bool⟩ u.sites

def forms (c : Context w [] σ) := (Syntax.forms c).sum (Traversal c)

variable (h : Meaning c) (X : Fact w.types σ Fin.elim0 → Bool)

def Traversal.interpret : Handler (Traversal c) (@Site.Value [] w.types Fin.elim0)
  | _, _, _, .rows _ u, vs, ρ => (u.children vs ρ).all X

def interpret : Handler (forms c) (@Site.Value [] w.types Fin.elim0) :=
  letI := w.types
  Handler.sum (Syntax.interpret (c := c) (T := w.types) Fin.elim0 h X) (Traversal.interpret (c := c) X)

variable (L : Library w c.visible) (ρ : @Env 0 _ w.types Fin.elim0 Γ)

/-- Recursion is confined to the exact positions recognized by the two
premise grammars. The rest uses the preceding world's installed rules. -/
noncomputable def Body.tree : {e : Surface.ExprNode} → Body c ls Γ e →
    Tree w.lookup c.visible [] (forms c) ls Γ e .bool
  | _, .ordinary _ ok => (Syntax.premise_iff.mp ok).choose.tree.mapForms Forms.left
  | _, .each u => .form (.inr (.rows L u)) fun i =>
      (u.read.operand i).tree.mapForms (fun t => .inl (.inl t))
  | _, .both op ok a b => .form (.inl (.inr (.both op ok)))
      (Fin.cons a.tree (Fin.cons b.tree (fun i => i.elim0)))
  | _, .paren a => .paren a.tree
  | _, .block a => .block a.tree

noncomputable def Body.enabled : {e : Surface.ExprNode} → Body c ls Γ e → Bool
  | _, .ordinary _ ok => (Syntax.premise_iff.mp ok).choose.enabled w.runtime Fin.elim0 h ρ
  | _, .each _ => true
  | _, .both _ _ a b => a.enabled && b.enabled
  | _, .paren a | _, .block a => a.enabled

/-- Interleave direct and mapped premises in the original source order. -/
noncomputable def Body.children : {e : Surface.ExprNode} → Body c ls Γ e → List (Fact w.types σ Fin.elim0)
  | _, .ordinary _ ok => (Syntax.premise_iff.mp ok).choose.children w.runtime Fin.elim0 h ρ
  | _, .each u => u.read.facts h ρ
  | _, .both _ _ a b => a.children ++ b.children
  | _, .paren a | _, .block a => a.children

noncomputable def Clause.conclusion {types r} (a : Clause c types r) :
    Syntax.Atom c (localNames r) a.locals r.relation.val r.args :=
  (Syntax.atom_iff.mp a.linked).choose

namespace Group
variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (g : Group E w s rs rules)

abbrev ctx := context E w s rs [] g.sig

/-- An assignment satisfying the guards provides a finite ground
instance. Even the same call in different rows occupies separate slots. -/
def ground (h : Meaning g.ctx) : Set (Semantics.SOS.Rule (Fact w.types g.sig Fin.elim0)) :=
  {q | ∃ k ρ, (g.clauses k).body.enabled h ρ = true ∧
    (g.clauses k).body.children h ρ = q.premises ∧
    (g.clauses k).conclusion.fact w.runtime Fin.elim0 h ρ = q.conclusion}

end Group
end Silmaril.Logic.Lem.Indreln.Source.Mapped
