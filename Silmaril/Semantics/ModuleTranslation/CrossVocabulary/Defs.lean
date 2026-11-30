module

public import Mathlib.Data.List.Forall2
public import Mathlib.Order.CompleteLatticeIntervals
public import Silmaril.Semantics.FunctionBag.Defs
public import Silmaril.Semantics.ModuleTranslation.Defs

/-! Cross-vocabulary syntax relations and the typed contents of a fixed function cut. -/

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.CrossVocabulary

open CategoryTheory

universe u

/-- Ordered input and output types. Both arities are preserved by a type relation. -/
structure Profile (Ty : Type u) where
  inputs : List Ty
  outputs : List Ty

namespace Profile

variable {A B C : Type u}

def map (f : A → B) (s : Profile A) : Profile B :=
  ⟨s.inputs.map f, s.outputs.map f⟩

def rel (r : SetRel A B) : SetRel (Profile A) (Profile B) :=
  {p | List.Forall₂ (fun a b => (a, b) ∈ r) p.1.inputs p.2.inputs ∧
       List.Forall₂ (fun a b => (a, b) ∈ r) p.1.outputs p.2.outputs}

end Profile

/-- A relation with prescribed index support. Composition of the underlying relations
uses one element of the intermediate total space, including its index. -/
abbrev Fiber {P Q : Type u} (support : SetRel P Q) (B : BodyFamily.{u,u} P)
    (C : BodyFamily.{u,u} Q) :=
  Set.Iic ({p | (p.1.1, p.2.1) ∈ support} : SetRel (Sigma B.body) (Sigma C.body))

namespace Fiber

variable {P Q : Type u} {B : BodyFamily.{u,u} P} {C : BodyFamily.{u,u} Q}
  {support : SetRel P Q}

/-- The heterogeneous relation at a particular pair of indices. -/
def atProfiles (r : Fiber support B C) (s : P) (t : Q) : SetRel (B s) (C t) :=
  {p | (⟨s, p.1⟩, ⟨t, p.2⟩) ∈ r.val}

/-- Restrict along a function on signatures, using the existing reindexed body family. -/
def along (f : P → Q) (r : Fiber support B C) : B ⟶ (BodyFamily.reindex f).obj C :=
  fun s => Fiber.atProfiles r s (f s)

/-- Enlarge the allowed index pairs while retaining the admitted syntax pairs. -/
def weaken {larger : SetRel P Q} (h : support ≤ larger) (r : Fiber support B C) :
    Fiber larger B C :=
  ⟨r.val, fun _ mem => h (r.property mem)⟩

def identity (B : BodyFamily.{u,u} P) : Fiber SetRel.id B B :=
  ⟨SetRel.id, fun _ h => congrArg Sigma.fst h⟩

def compose {T : Type u} {D : BodyFamily.{u,u} T} {next : SetRel Q T}
    (r : Fiber support B C) (q : Fiber next C D) : Fiber (support.comp next) B D :=
  ⟨SetRel.comp r.val q.val, fun _ ⟨m, left, right⟩ => ⟨m.1, r.property left, q.property right⟩⟩

/-- The graph of a body map covering a map on signatures. -/
def graph (f : P → Q) (lower : ∀ s, B s → C (f s)) : Fiber f.graph B C :=
  ⟨(fun p : Sigma B.body => (⟨f p.1, lower p.1 p.2⟩ : Sigma C.body)).graph,
    fun _ h => congrArg Sigma.fst h⟩

end Fiber

/-- Both syntax and declaration payloads may depend on the full profile.
A declaration payload can carry ABI, contract, or other port evidence. -/
structure Syntax where
  Ty : Type u
  Decl : BodyFamily.{u,u} (Profile Ty)
  Body : BodyFamily.{u,u} (Profile Ty)

/-- The type correspondence bounds the declaration and body relations independently. -/
structure Arrow (A B : Syntax.{u}) where
  types : SetRel A.Ty B.Ty
  declarations : Fiber (Profile.rel types) A.Decl B.Decl
  bodies : Fiber (Profile.rel types) A.Body B.Body

namespace Arrow

variable {A B : Syntax.{u}}

/-- The complete lattice of declaration and body relations above a fixed type
correspondence. Its bottom retains that correspondence and admits no syntax pairs. -/
abbrev Over (A B : Syntax.{u}) (r : SetRel A.Ty B.Ty) :=
  Fiber (Profile.rel r) A.Decl B.Decl × Fiber (Profile.rel r) A.Body B.Body

def ofFiber {r : SetRel A.Ty B.Ty} (fiber : Over A B r) : Arrow A B :=
  ⟨r, fiber.1, fiber.2⟩

def Included (r q : Arrow A B) : Prop :=
  r.types ≤ q.types ∧ r.declarations.val ≤ q.declarations.val ∧ r.bodies.val ≤ q.bodies.val

/-- Test a definition's declaration and body at the same two profiles. -/
def definition (r : Arrow A B) :
    SetRel (Σ s, A.Decl s × A.Body s) (Σ t, B.Decl t × B.Body t) :=
  {p | (p.1.2.1, p.2.2.1) ∈ Fiber.atProfiles r.declarations p.1.1 p.2.1 ∧
       (p.1.2.2, p.2.2.2) ∈ Fiber.atProfiles r.bodies p.1.1 p.2.1}

end Arrow

/-- The ordered inventory and cut are shared by both endpoints. A node can carry a
scoped owner and slot ID. Each port retains its cut ID and its symbol, which may differ.
Closed wires retain their endpoints and site. -/
structure BagShape where
  definitions : List (FunctionBag.FunctionId × String)
  wires : List FunctionBag.Wire
  imports : List (CallComponent.Import FunctionBag.FunctionId Nat × String)
  exports : List (CallComponent.Entry FunctionBag.FunctionId Nat × String)
  types : List String
  state : List String

/-- Keep the scoped inventory, closed wires, and cut and symbol of every port.
The caller supplies definition symbols and the names of type and state declarations. -/
def BagShape.ofFunctionBag {ABI Effect : Type} (cut : FunctionBag.Shape ABI Effect)
    (symbol : FunctionBag.FunctionId → String) (types state : List String) : BagShape where
  definitions := cut.members.map fun id => (id, symbol id)
  wires := cut.wires
  imports := cut.imports.map fun port => (port.cut, port.symbol)
  exports := cut.exports.map fun port => (port.cut, port.symbol)
  types := types
  state := state

/-- Typed contents at fixed slots. Validity of the cut, ABI handoff across a wire,
and residual or effect coverage can be supplied by a client at this interface. -/
structure Bag (shape : BagShape) (A : Syntax.{u}) where
  types : Fin shape.types.length → A.Ty
  state : Fin shape.state.length → A.Ty
  imports : Fin shape.imports.length → Sigma A.Decl.body
  exports : Fin shape.exports.length → Sigma A.Decl.body
  definitions : Fin shape.definitions.length → (Σ s, A.Decl s × A.Body s)

namespace Bag

/-- Read the selected typed bodies at their original member IDs. Each port elaborator
receives the full original row, including ABI and effects. The original bag retains
the residual inventory. -/
def ofFunctionBag {ABI Effect Residual : Type} {cut : FunctionBag.Shape ABI Effect}
    {A : Syntax.{0}} {symbol : FunctionBag.FunctionId → String} {typeNames stateNames : List String}
    (bag : FunctionBag.Bag cut (Σ p, A.Decl p × A.Body p) Residual)
    (types : Fin typeNames.length → A.Ty) (state : Fin stateNames.length → A.Ty)
    (importDecl : FunctionBag.Import ABI Effect → Sigma A.Decl.body)
    (exportDecl : FunctionBag.Export ABI Effect → Sigma A.Decl.body) :
    Bag (BagShape.ofFunctionBag cut symbol typeNames stateNames) A where
  types := types
  state := state
  imports i := importDecl (cut.imports.get (i.cast (by simp [BagShape.ofFunctionBag])))
  exports i := exportDecl (cut.exports.get (i.cast (by simp [BagShape.ofFunctionBag])))
  definitions i :=
    let slot : Fin cut.members.length := i.cast (by simp [BagShape.ofFunctionBag])
    bag.body ⟨cut.members.get slot, List.get_mem _ _⟩

variable {shape : BagShape} {A B : Syntax.{u}}

/-- Every row is checked. All endpoints share the exact inventory and cut by index.
Named types and state use the sort relation, while both kinds of port use the
profile-indexed declaration relation. -/
def rel (r : Arrow A B) : SetRel (Bag shape A) (Bag shape B) :=
  {p | (∀ i, (p.1.types i, p.2.types i) ∈ r.types) ∧
       (∀ i, (p.1.state i, p.2.state i) ∈ r.types) ∧
       (∀ i, (p.1.imports i, p.2.imports i) ∈ r.declarations.val) ∧
       (∀ i, (p.1.exports i, p.2.exports i) ∈ r.declarations.val) ∧
       (∀ i, (p.1.definitions i, p.2.definitions i) ∈ r.definition)}

end Bag

end Silmaril.Semantics.ModuleTranslation.CrossVocabulary
