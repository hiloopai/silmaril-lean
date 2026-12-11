module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Check

/-! # Typed constructors, predicates and checkers for this site only -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Group

open Core Generation
open Elaboration (World Scope Frame Entry Key)
variable {f : Family} {w : World} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Group f w s rs cs) (C : f.Codec w.types) (Q : Adapter.Full w.types)

abbrev ctor (k : Fin cs.length) := f.shape.ctor (g.slot k)

abbrev childTypes (k : Fin cs.length) := fun j => f.wit ((g.ctor k).child j)

def ctorType (k : Fin cs.length) : Ty 0 :=
  Ty.arrows (g.ctor k).locals.types (Ty.arrows (g.childTypes k) (f.wit (g.ctor k).head))

def make (k : Fin cs.length) : @Val 0 w.types Fin.elim0 (g.ctorType k) :=
  letI := w.types
  Curried.curry Fin.elim0 (g.ctor k).locals.types _ fun ρ =>
    Curried.curry Fin.elim0 (g.childTypes k) _ fun vs =>
      C.value _ (.node (g.slot k) ρ (fun j => (C.value _).symm (vs j)))

def predicate (i : f.Id) : @Val 0 w.types Fin.elim0 (predicateTypes f.sig i) :=
  letI := w.types
  Curried.curry Fin.elim0 (f.sig i).types .bool (fun xs => (g.site C).accepts Q ⟨i, xs⟩)

def run {i : f.Id} := (g.site C).read C.eqs ((g.site C).accepts Q) (i := i)

def checker (i : f.Id) : @Val 0 w.types Fin.elim0 (f.chk i) :=
  letI := w.types
  fun v => C.results.maybeAt Fin.elim0 _ ((g.run C Q ((C.value i).symm v)).map
    (Adapter.bundle C.results Fin.elim0 (f.sig i).types))

inductive Symbol : Scheme → Type where
  | rel (j : Fin rs.length) : Symbol ⟨0, predicateTypes f.sig (g.current j)⟩
  | check (j : Fin rs.length) : Symbol ⟨0, f.chk (g.current j)⟩
  | ctor (k : Fin cs.length) : Symbol ⟨0, g.ctorType k⟩

abbrev fragment : Fragment := ⟨g.Symbol⟩

def model : @Model w.types g.fragment
  | _, .rel j, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.predicate C Q (g.current j)
  | _, .check j, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.checker C Q (g.current j)
  | _, .ctor k, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.make C k

def symbols : List (Entry g.fragment) :=
  (List.ofFn fun j => ⟨_, .rel j⟩) ++ (List.ofFn fun j => ⟨_, .check j⟩) ++
    (List.ofFn fun k => ⟨_, .ctor k⟩)

def name : Entry g.fragment → String
  | ⟨_, .rel j⟩ => (f.member (g.current j)).name
  | ⟨_, .check j⟩ => (f.member (g.current j)).checker
  | ⟨_, .ctor k⟩ => constructorName (g.clause k).direct

def key (c : Entry g.fragment) : Key := f.path ++ [g.name c]

def table : List (Key × Entry g.fragment) := g.symbols.map fun c => (g.key c, c)

def Advertised : Prop :=
  let names := g.symbols.map g.name
  names = (Adapter.publication s rs cs).values ∧ names.Nodup ∧ "&&" ∉ names ∧
    ∀ x ∈ names, (w.lookup (f.path ++ [x])).isNone

instance : Decidable g.Advertised := by unfold Advertised; infer_instance

/-- Values and identities of all generated symbols and the original
runtime are fixed, even in a later frame. -/
def Represents (v : Frame) : Prop :=
  ∃ (ht : v.types = w.types) (u : Hom (w.frag.sum g.fragment) v.frag),
    @Model.reduct w.types _ _ u (v.runtimeAt ht) = @Model.sum w.types _ _ w.runtime (g.model C Q) ∧
    ∀ c, v.lookup (g.key c) = some (c.map (Hom.right.comp u))

end Silmaril.Logic.Lem.Indreln.Source.Separate.Group
