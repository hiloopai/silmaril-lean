module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ Δ : List VarSort} {m n : Nat}

/-- The part of type well-formedness metadata expressible using lifetime terms. -/
abbrev CallRequirements (Γ : List VarSort) := RecursiveBody.Requirements (LftTerm Γ)

def CallRequirements.empty : CallRequirements Γ := ⟨[], []⟩

def CallRequirements.append (first rest : CallRequirements Γ) : CallRequirements Γ :=
  ⟨first.lifetimes ++ rest.lifetimes, first.external ++ rest.external⟩

def CallRequirements.borrowed (κ : LftTerm Γ) (inside : CallRequirements Γ) : CallRequirements Γ :=
  ⟨[κ], inside.external ++ inside.lifetimes.map (κ, ·)⟩

def CallRequirements.subst (σ : Substitution Γ Δ) (requirements : CallRequirements Γ) :
    CallRequirements Δ :=
  ⟨requirements.lifetimes.map (Atom.replace σ), Edges.replace σ requirements.external⟩

def CallRequirements.interp {GF : BundledGFunctors} [TypeG GF]
    (requirements : CallRequirements Γ) (env : Env GF Γ) : RecursiveBody.Requirements :=
  ⟨requirements.lifetimes.map env.resolveLft, Edges.interp env requirements.external⟩

/-- A free type slot may declare its two ordered `TyWf` lists in the
ambient lifetime scope. Unused slots need no declaration. -/
abbrev SlotRequirements (Γ : List VarSort) := Var Γ .type → Option (CallRequirements Γ)

def SlotRequirements.empty : SlotRequirements Γ := fun _ => none

def SlotRequirements.weaken (slots : SlotRequirements Γ) (b : VarSort) :
    SlotRequirements (b :: Γ) := fun i => by
  cases i with
  | here => exact none
  | there i => exact (slots i).map (CallRequirements.subst (fun {s} j => Term.var s (.there j)))

def SlotRequirements.liftLfts (slots : SlotRequirements Γ) : (m : Nat) → SlotRequirements (lfts Γ m)
  | 0 => slots
  | m + 1 => (SlotRequirements.liftLfts slots m).weaken .lft

/-- This relation only restricts the metadata attached to declared slots.
The underlying packed type and its width can vary across valuations. -/
def SlotRequirements.Valid {GF : BundledGFunctors} [TypeG GF]
    (slots : SlotRequirements Γ) (env : Env GF Γ) : Prop :=
  ∀ i required, slots i = some required → required.interp env = (env.lookup i).requirements

mutual
  /-- Reify metadata from syntax and declared outer slots. Recursive
  self is handled by the body's two-pass calculation. -/
  def Ty.callRequirements {Γ : List VarSort} (ty : Ty Γ)
      (slots : SlotRequirements Γ := SlotRequirements.empty) : Option (CallRequirements Γ) :=
    match ty with
    | .var i => slots i
    | .recursiveData body _ => some body.fixedRequirements
    | .recursiveOpen body _ params => (params.parameterRequirements slots).map body.fixedRequirements
    | .boolean | .integer | .uninit _ | .function .. => some .empty
    | .owned _ ty | .box ty => ty.callRequirements slots
    | .unique κ ty | .shared κ ty => (ty.callRequirements slots).map (CallRequirements.borrowed κ)
    | .product fields | .sum fields => fields.callRequirements slots

  def Types.callRequirements {Γ : List VarSort} {n : Nat} (tys : Types Γ n)
      (slots : SlotRequirements Γ := SlotRequirements.empty) : Option (CallRequirements Γ) :=
    match tys with
    | .nil => some .empty
    | .cons ty rest => do
      let first ← ty.callRequirements slots
      let rest ← rest.callRequirements slots
      pure (first.append rest)

  /-- Keep recursive parameters separate and in their original slots. -/
  def Types.parameterRequirements {Γ : List VarSort} {n : Nat} (tys : Types Γ n)
      (slots : SlotRequirements Γ) : Option (Fin n → CallRequirements Γ) :=
    match tys with
    | .nil => some Fin.elim0
    | .cons ty rest => do
      let first ← ty.callRequirements slots
      let rest ← rest.parameterRequirements slots
      pure (Fin.cases first rest)
end

/-- Each declared slot must be replaced by syntax that reifies to the
substituted metadata. This includes both renamed slots and concrete types. -/
def SlotRequirements.Compatible (source : SlotRequirements Γ) (σ : Substitution Γ Δ)
    (target : SlotRequirements Δ) : Prop :=
  ∀ i required, source i = some required →
    ((σ i : Ty Δ).callRequirements target) = some (required.subst σ)

/-- Ambient edges have been weakened past this new lifetime slot. -/
def freshCallEdges (lent : List (LftTerm Γ)) : Edges (.lft :: Γ) :=
  lent.map (fun κ => (.var .here, κ.replace Substitution.weakenLft))

def CallRequirements.callEdges (requirements : CallRequirements Γ) : Edges (.lft :: Γ) :=
  Edges.replace Substitution.weakenLft requirements.external ++ freshCallEdges requirements.lifetimes

/-- Frozen `FP_wf` in the scope of the callee binders, with a separate
nearest lifetime slot for the actual fresh call lifetime. -/
def CallSignature.binderExternal (sig : CallSignature Γ m n)
    (slots : SlotRequirements Γ := SlotRequirements.empty) :
    Option (Edges (.lft :: lfts Γ m)) := do
  let args ← sig.args.callRequirements (slots.liftLfts m)
  let result ← sig.result.callRequirements (slots.liftLfts m)
  pure (sig.declared ++ args.callEdges ++ result.callEdges)

/-- Substitute the ordinary selected lifetimes below the fresh binder. -/
def CallSignature.externalSyntax (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m)
    (slots : SlotRequirements Γ := SlotRequirements.empty) : Option (Edges (.lft :: Γ)) :=
  (sig.binderExternal slots).map (Edges.replace (Substitution.lift (Substitution.selectLfts selected) .lft))

/-- Structural satisfaction of an ordered external context. Each edge
uses a path in the external premises and local parent graph. -/
inductive ExternalSat (E : Edges Γ) (L : LocalLifetimes Γ) : Edges Γ → Prop where
  | nil : ExternalSat E L []
  | cons {short long : LftTerm Γ} {rest : Edges Γ} :
      LifetimeIncl E L short long → ExternalSat E L rest → ExternalSat E L ((short, long) :: rest)

def CallSignature.ExternalCertificate (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) (E : Edges Γ) (L : LocalLifetimes Γ)
    (lent : List (LftTerm Γ)) (slots : SlotRequirements Γ := SlotRequirements.empty) : Prop :=
  ∃ target, sig.externalSyntax selected slots = some target ∧
    ExternalSat (freshCallEdges lent ++ E.replace Substitution.weakenLft)
      (L.replace Substitution.weakenLft) target

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
