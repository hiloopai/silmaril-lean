module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Models.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Thms

/-! # Observational classes of admitted cyclic programs -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory
open Silmaril.Logic.Institution (Room Inst)
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel)
open Interaction.Typed.Ordered

universe u v
variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K] {I : Entry.Interface κ V K}
  {P Q : FlatInstitution.Signature.{u, v} κ}

/-- A positional table with an existence proof of syntactic provenance.
The proof stores no preferred source or inverse compiler. -/
abbrev Image (P : FlatInstitution.Signature.{u, v} κ) (I : Entry.Interface κ V K) :=
  {t : EntryInstitution.Table P I.context I.external // ∃ a : Entry.RTL P I, a.versioned.table = t}

def normalize (a : Entry.RTL P I) : Image P I := ⟨a.versioned.table, a, rfl⟩

def Image.map (t : Image P I) (f : P ⟶ Q) : Image Q I :=
  ⟨t.val.map f, by obtain ⟨a, h⟩ := t.property; exact ⟨a.map f, congrArg (·.map f) h⟩⟩

variable [AtomValues κ] {m : Type (u + 1) → Type (u + 1)} [Monad m]
attribute [local instance] typeModel

abbrev Input (I : Entry.Interface κ V K) := Monadic.Env I.context.toList
abbrev Result (κ : Type (u + 1)) [AtomValues κ] := Interaction.Transfer (Atoms κ)

/-- Extensional observations are indexed by all compatible models and all
typed inputs of this interface. -/
abbrev Observation (m : Type (u + 1) → Type (u + 1)) [Monad m]
    (I : Entry.Interface κ V K) (P : FlatInstitution.Signature.{u, v} κ) :=
  Model m P → Input I → m (Result κ)

def rename (f : P ⟶ Q) (x : Observation m I P) : Observation m I Q :=
  fun M => x (reduct f M)

section Denotation
variable [Iterate m] (zero : Failure m)

def rtlTransfer (a : Entry.RTL P I) : Observation m I P :=
  fun M ρ => rtlRun zero M.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

def namedTransfer (a : Entry.SSA P I) : Observation m I P :=
  fun M ρ => ssaRun zero M.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

/-- Independent block interpretations. The unknowns in this system
contain a body, so the opcode carrier lives in the model universe. -/
def rtlDen {S : FlatInstitution.Signature.{u, u + 1} κ} (a : Entry.RTL S I) : Observation m I S :=
  fun M ρ => rtlBlocks zero M.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

def namedDen {S : FlatInstitution.Signature.{u, u + 1} κ} (a : Entry.SSA S I) : Observation m I S :=
  fun M ρ => namedBlocks zero M.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

variable [LawfulMonad m] [LawfulElgotMonad m]

/-- The denotation is defined on all open tables, including those outside
the compiler image. It depends only on the typed positional region. -/
noncomputable def positionalDen (t : EntryInstitution.Table P I.context I.external) : Observation m I P :=
  fun M ρ => denoteAt M.instructions t.typed.erase ρ

end Denotation

variable (σ : Type (u + 1))

def rtlOp (a : Entry.RTL P I) : Observation (May σ) I P :=
  fun M ρ => rtlOutcomes M.raw a.source I.exits (Entry.store I.names I.context (toRecord I.context ρ))

def positionalOp (t : EntryInstitution.Table P I.context I.external) : Observation (May σ) I P :=
  fun M ρ => outcomes M.raw (Entry.inputEnv I.context (toRecord I.context ρ)) t.code.erase

/-- A signature-indexed set of realized observations. A program class is
represented by its observation function, so representatives with the same
behavior in every model are identified. -/
structure Language (m : Type (u + 1) → Type (u + 1)) [Monad m] (I : Entry.Interface κ V K) where
  programs : (P : FlatInstitution.Signature.{u, v} κ) → Set (Observation m I P)
  closed : ∀ {P Q} (f : P ⟶ Q) {x}, x ∈ programs P → rename f x ∈ programs Q

namespace Language

variable (X Y : Language.{u, v} m I) (R : m (Result κ) → m (Result κ) → Prop)

/-- Sentences compare two program classes at every common input. -/
def room (P : FlatInstitution.Signature.{u, v} κ) :
    Room.{max (u + 1) v, max (u + 1) v, max (u + 1) v} where
  Sen := X.programs P × X.programs P
  Mod := Cat.of (Discrete (Model m P))
  Sat M pair := ∀ ρ, R (pair.1.val M.as ρ) (pair.2.val M.as ρ)

def map (f : P ⟶ Q) (a : X.programs P) : X.programs Q :=
  ⟨rename f a.val, X.closed f a.property⟩

def institution :
    Inst.{max (u + 1) (v + 1), max (u + 1) v, max (u + 1) v, max (u + 1) v, max (u + 1) v} :=
  ⟨FlatInstitution.Signature.{u, v} κ, {
    obj := X.room R
    map f := ⟨fun s => (X.map f s.1, X.map f s.2),
      Discrete.functor fun M => Discrete.mk (reduct f M), fun _ _ => Iff.rfl⟩
    map_id _ := Room.hom_ext rfl (CategoryTheory.Functor.ext fun _ => rfl)
    map_comp _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext fun _ => rfl) }⟩

/-- An equality of realized behaviors induces inverse, natural sentence
maps. In both directions the model functor is the identity. -/
def comparison (same : ∀ P, X.programs P = Y.programs P) :
    (X.institution R).I ≅ (Y.institution R).I :=
  NatIso.ofComponents (fun P => {
    hom := ⟨fun s => (⟨s.1.val, (same P) ▸ s.1.property⟩, ⟨s.2.val, (same P) ▸ s.2.property⟩),
      𝟭 _, fun _ _ => Iff.rfl⟩
    inv := ⟨fun s => (⟨s.1.val, (same P).symm ▸ s.1.property⟩, ⟨s.2.val, (same P).symm ▸ s.2.property⟩),
      𝟭 _, fun _ _ => Iff.rfl⟩
    hom_inv_id := Room.hom_ext rfl rfl
    inv_hom_id := Room.hom_ext rfl rfl }) fun _ =>
      Room.hom_ext rfl (CategoryTheory.Functor.ext fun _ => rfl)

end Language
end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
