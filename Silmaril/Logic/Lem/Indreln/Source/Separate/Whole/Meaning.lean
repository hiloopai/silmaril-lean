module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Defs

/-! # Primitive meaning of a separate relation installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
open Core Generation Development
open Elaboration (World Scope Extension Publication)

variable {w v : World} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  {f : Family} (g : Group f w s rs cs) (C : f.Codec w.types) (M : @Model w.types w.frag)

/-- Interpret the original canonical keys in the candidate preceding model. -/
def inputs (i : f.Id) : Option (Input w.types f.sig f.shape i) :=
  (g.prior i).map fun a => decode C i (M _ a.val.pred.val Fin.elim0) (M _ a.val.check.val Fin.elim0)

/-- Closure uses the typed *source* trees, including the scoped map and
all operations. Earlier checker results impose no restriction on closure. -/
def Closed (X : Relations w.types f.sig Fin.elim0) : Prop :=
  letI := w.types
  let h : Mapped.Meaning (f.ctx w s rs) :=
    Reconstruction.Expression.Installed.interpret (ps := []) (ns := s.visible) M Fin.elim0
  (∀ i a, inputs g C M i = some a → ∀ xs, a.pred xs = true → xs ∈ X i) ∧
    ∀ k ρ, (g.premise k).denote M Fin.elim0
      (Mapped.Coverage.Inputs.interpret (c := f.ctx w s rs) M h (Mapped.truth X)) ρ = true →
      ((g.clause k).conclusion.fact M Fin.elim0 h ρ).holds X

def facts : Relations w.types f.sig Fin.elim0 := fun i => {xs | ∀ X, Closed g C M X → xs ∈ X i}

/-- Re-evaluate the aligned direct calls, guard, mapped rows and head.
Constructor fields keep the original order and nominal indices. -/
def row (k : Fin cs.length) : Row w.types f.sig (f.shape.ctor (g.slot k)) :=
  let a := g.clause k
  let r : Row w.types f.sig (layout a.direct) := fun ρ =>
    ⟨guards M Fin.elim0 ρ a.direct.premise, fun j => ((child a.direct j).fact M Fin.elim0 ρ).2,
      Mapped.Coverage.Inputs.rows M ρ a.body, (a.head.fact M Fin.elim0 ρ).2⟩
  (g.aligns k).2.1 ▸ r

abbrev Reads (f : Family) (T : TypeModel) :=
  ∀ i, f.shape.value T Fin.elim0 i → Option (Args T f.sig Fin.elim0 i)

/-- Equations on a *particular* witness. At a boundary the old checker
receives the entire subtree. At a local rule every child must return
the required tuple. Unassigned slots can never supply evidence. -/
structure Checks (R : Reads f w.types) : Prop where
  prior : ∀ i a, inputs g C M i = some a → R i = a.read
  node : ∀ k ρ sub xs,
    let z := row g M k ρ
    R _ (.node (g.slot k) ρ sub) = some xs ↔ z.guards = true ∧
      (∀ j, R _ (sub j) = some (z.direct j)) ∧ (∀ x ∈ z.mapped, x.holds (facts g C M)) ∧ z.head = xs
  absent : ∀ k, inputs g C M (f.shape.ctor k).head = none → (∀ j, g.slot j ≠ k) →
    ∀ ρ sub, R _ (.node k ρ sub) = none

/-- All public symbols in one assignment. The checker equation includes
failure and every bundled component, even at arity zero. -/
structure Matches (Y : @Model w.types g.fragment) : Prop where
  predicate : ∀ j xs, letI := w.types
    Curried.uncurry Fin.elim0 (f.sig (g.current j)).types .bool (Y _ (.rel j) Fin.elim0) xs = true ↔
      xs ∈ facts g C M (g.current j)
  constructor : ∀ k, Y _ (.ctor k) Fin.elim0 = g.make C k
  checker : ∃ R, Checks g C M R ∧ ∀ j tree,
    (C.results.maybeAt Fin.elim0 _).symm (Y _ (.check j) Fin.elim0 (C.value _ tree)) =
      (R (g.current j) tree).map (Adapter.bundle C.results Fin.elim0 (f.sig (g.current j)).types)

def specification : PrimitiveRelation w.frag g.fragment :=
  fun old Y => ∃ ht : old.types = w.types,
    let M := ht ▸ old.terms
    @Model.reduct w.types _ _ w.data M = @Data.model w.types ∧
    @Model.reduct w.types _ _ w.lists M = @Lists.model w.types ∧
    (∀ x : SymbolAt w.frame ["Bool", "&&"] (.arr .bool (.arr .bool .bool)),
      s.visible.values.lookup "&&" = some ["Bool", "&&"] → M _ x.val = w.runtime _ x.val) ∧
    (∀ h, Mapped.Coverage.Inputs.Operations (s := s) M (g.library h)) ∧ Matches g C M (ht ▸ Y)

variable {t : Surface.Target} {T : TypeModel} {c : f.Codec T} {e : Extension w v} {d : Surface.Decl} {p : Publication}

def realizes (a : Evidence t c e s d p) (N : Interpretation v.frag) : Prop :=
  N.reduct a.embed ∈ (primitives (specification a.group a.codec)).admitted

def meaning (t : Surface.Target) (c : f.Codec T) : Standard.Denotation.Whole.Meaning (contract t c) :=
  fun {_ _ e s d p} x N => law t c x ∧ ∀ a : Evidence t c e s d p, x = a.installation → realizes a N

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
