module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Defs

/-! # Predicate interpretations for later declarations

Quantification over finite certificates defines a predicate on the
designated carriers. Option provides a point even for an empty
certificate type. This interpretation is mathematical. It performs no
bounded search and requires the full predicate model.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Group

open Core
open Elaboration (World Scope Key Entry)
variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (g : Group E w s rs rules)
  (Q : Adapter.Full w.types) (i : Fin rs.length)

def accepts (xs : Args w.types g.sig Fin.elim0 i) : Bool :=
  let eqs := Q.eqArgs g.sig w.types Fin.elim0
  let A := Generation.Mapped.Certificate g.demands i
  !(Q.val _ .all (fun _ => ⟨Option A, none⟩) (fun v =>
    !(Generation.agrees eqs (v.bind (Generation.Mapped.verify w.runtime g.demands eqs)) xs)))

def predicates : @Model w.types (declarations g.sig)
  | _, .rel j, δ =>
    letI := w.types
    (Subsingleton.elim Fin.elim0 δ) ▸ Curried.curry Fin.elim0 (g.sig j).types .bool (g.accepts Q j)

open Generation
open Adapter (HasW witnessName named Results maybeTy bundleTy bundle)

def witnessType : Ty 0 := named s.path (witnessName rs i)

def childTypes (k : Slot g.block) : Ctx 0 (calls (clause g.block k).premise).length :=
  fun j => witnessType (s := s) (child (clause g.block k) j).rel

def constructorType (k : Slot g.block) : Ty 0 :=
  let r := clause g.block k
  Ty.arrows r.locals.types (Ty.arrows (g.childTypes k) (witnessType (s := s) r.head.rel))

def checkerType : Ty 0 :=
  .arr (witnessType (s := s) i) (maybeTy (bundleTy (g.sig i).types))

/-- Compare the proposed nominal layout against the actual direct child
fields of the checked source. No code or validity evidence is an input. -/
structure Codecs where
  results : Results w.types
  wit : ∀ j, HasW rs j → Witness w.types Fin.elim0 g.block j ≃ @Val 0 w.types Fin.elim0 (witnessType (s := s) j)

def codecs? {old} (ls : Adapter.Layouts) (ok : ls.Realizes old w.types) (res : Results w.types) :
    Option g.Codecs :=
  let pick j := ls.carrierOver s.path (witnessName rs j) ok j (shape g.block)
  if h : ∀ j, HasW rs j → (pick j).isSome then
    some ⟨res, fun j hw => (pick j).get (h j hw) Fin.elim0⟩
  else none

variable (C : g.Codecs)

def make (k : Slot g.block) (hw : HasW rs (clause g.block k).head.rel) :
    @Val 0 w.types Fin.elim0 (g.constructorType k) :=
  letI := w.types
  let r := clause g.block k
  Curried.curry Fin.elim0 r.locals.types _ fun ρ =>
    Curried.curry Fin.elim0 (g.childTypes k) _ fun vs =>
      C.wit _ hw (.node k ρ (fun j => (C.wit _ ((g.deps.2 k j).1 hw)).symm (vs j)))

def test (f : Fact w.types g.sig Fin.elim0) := g.accepts Q f.1 f.2

def checker (hc : (rs.get i).check.isSome) : @Val 0 w.types Fin.elim0 (g.checkerType i) :=
  letI := w.types
  fun v => C.results.maybeAt Fin.elim0 (bundleTy (g.sig i).types)
    ((Generation.Mapped.check w.runtime g.demands (Q.eqArgs g.sig w.types Fin.elim0) (g.test Q)
      ((C.wit i (g.deps.1 i hc)).symm v)).map (bundle C.results Fin.elim0 (g.sig i).types))

inductive Symbol : Scheme → Type where
  | rel (j : Fin rs.length) : Symbol ⟨0, predicateTypes g.sig j⟩
  | ctor (k : Slot g.block) (hw : HasW rs (clause g.block k).head.rel) : Symbol ⟨0, g.constructorType k⟩
  | check (j : Fin rs.length) (hc : (rs.get j).check.isSome) : Symbol ⟨0, g.checkerType j⟩

abbrev fragment : Fragment := ⟨g.Symbol⟩

def model : @Model w.types g.fragment
  | _, .rel j, δ => g.predicates Q _ (.rel j) δ
  | _, .ctor k hw, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.make C k hw
  | _, .check j hc, δ => (Subsingleton.elim Fin.elim0 δ) ▸ g.checker Q j C hc

def symbols : List (Entry g.fragment) :=
  (List.ofFn fun j => ⟨_, .rel j⟩) ++
    ((List.finRange rs.length).filterMap fun j =>
      if h : (rs.get j).check.isSome then some ⟨_, .check j h⟩ else none) ++
    ((List.finRange g.block.rules.length).filterMap fun k =>
      if h : HasW rs (clause g.block k).head.rel then some ⟨_, .ctor k h⟩ else none)

def spelling : Entry g.fragment → String
  | ⟨_, .rel j⟩ => g.block.names j
  | ⟨_, .ctor k _⟩ => constructorName (clause g.block k)
  | ⟨_, .check j h⟩ => ((rs.get j).check.get h).val

def lookup (k : Key) := g.symbols.find? fun c => s.key (g.spelling c) == k

def Advertised : Prop :=
  let names := g.symbols.map g.spelling
  names = (Adapter.publication s rs rules).values ∧ names.Nodup ∧ ∀ x ∈ names, (w.lookup (s.key x)).isNone

instance : Decidable g.Advertised := by unfold Advertised; infer_instance

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Group
