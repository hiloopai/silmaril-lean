module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Meaning
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Exact syntax of the public definition and its incoming fold slot -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single
open Core Elaboration CrossTarget.Scheduled
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {w v : World}

namespace Matrix
variable {d : Surface.DeclNode} (m : Matrix P t w s d)

def slotType : Ty 0 :=
  match m with
  | .collect u .. => u.program.type
  | .predicate u .. => u.program.helper.arr u.program.type
  | .traversal u .. => u.tree.type

abbrev Slot := w.frag.Const ⟨0, m.slotType⟩

def reference (δ : TyEnv 0) : @Val 0 w.types δ m.slotType :=
  letI := w.types
  match m with
  | .collect u _ _ h .. => u.program.run δ h
  | .predicate u _ _ h .. => u.program.run δ h
  | .traversal u _ _ _ h .. => u.tree.run h δ

/-- A preceding predicate can vary with the model. The fold slot
must work for every such predicate. -/
def fold (M : @Model w.types w.frag) (δ : TyEnv 0) : m.Fn δ :=
  letI := w.types
  match m with
  | .collect u _ _ h .. => u.program.run δ h
  | .predicate u _ _ h _ _ g => u.program.run δ h (earlier M δ g)
  | .traversal u _ _ _ h .. => u.tree.run h δ

def body : m.Slot → Elaboration.Body w.frag m.scheme :=
  match m with
  | .collect .. | .traversal .. => fun c => Indreln.Binders.global c
  | .predicate _ _ _ _ _ _ g => fun c => .app (Indreln.Binders.global c) g.term

end Matrix

variable {d : Surface.Decl} {p : Publication} {e : Extension w v}

/-- Syntax, dependencies, exported key and saved Core term refer to
one transition. There is no negative premise about unrelated policies. -/
structure Job (P : Datatype.Adapter.Prepared) (t : Surface.Target) (e : Extension w v)
    (s : Scope) (d : Surface.Decl) (p : Publication) where
  target : ∃ r, w.rules = some r ∧ r.target = t
  types : w.types = P.types
  matrix : Matrix P t w s d.val
  publication : p = matrix.publication
  free : w.lookup (s.key matrix.name) = none ∧ w.familyAt (s.key matrix.name) = none
  slot : matrix.Slot
  agrees : w.runtime _ slot = matrix.reference
  symbol : v.frag.Const matrix.scheme
  found : v.lookup (s.key matrix.name) = some ⟨_, symbol⟩
  saved : Stored v (s.key matrix.name) (s := matrix.scheme) ((matrix.body slot).map e.hom)

def Job.plan (j : Job P t e s d p) : Reconstruction.Whole.Plan d :=
  fun _ => .single j.matrix.context

def contract (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Reconstruction.Whole.Contract :=
  fun e s d p q => ∃ j : Job P t e s d p, q = j.plan

def Job.installation (j : Job P t e s d p) : Reconstruction.Whole.Installation (contract P t) e s d p :=
  ⟨j.plan, ⟨j, rfl⟩, fun i _ => j.matrix.tree i⟩

def Matches (P : Datatype.Adapter.Prepared) (t : Surface.Target) :
    Reconstruction.Whole.Contract.Law (contract P t) :=
  fun {_ _ e s d p} x => ∃ j : Job P t e s d p, x = j.installation

/-- The preceding library and the unnamed fold primitive must have
their specified meanings. There is no premise on the public function. -/
def Job.Inputs (j : Job P t e s d p) (M : @Model w.types w.frag) : Prop :=
  j.matrix.laws M ∧ M _ j.slot = j.matrix.reference

theorem Job.runtime_inputs (j : Job P t e s d p) : j.Inputs w.runtime :=
  ⟨j.matrix.runtime_laws, j.agrees⟩

def Job.Solves (j : Job P t e s d p) (N : @Model w.types v.frag) : Prop :=
  letI := w.types
  ∀ δ f, j.matrix.Satisfies (N.reduct e.hom) δ f ↔ f = N _ j.symbol δ

/-- Always require the saved equation, even at other carriers. At
the realized carriers and valid inputs require the unique direct
solution for the very same operand trees. -/
def meaning (P : Datatype.Adapter.Prepared) (t : Surface.Target) :
    Standard.Denotation.Whole.Meaning (contract P t) :=
  fun {w v e s d p} x N =>
    Matches P t x ∧ ∀ j : Job P t e s d p, x = j.installation →
      (letI := N.types; N.terms _ j.symbol = (j.matrix.body j.slot).value (N.terms.reduct e.hom)) ∧
      ∀ M : @Model w.types v.frag, N = ⟨_, M⟩ →
        j.Inputs (@Model.reduct w.types _ _ e.hom M) → j.Solves M

end Silmaril.Logic.Lem.Recursion.Nominal.Single
