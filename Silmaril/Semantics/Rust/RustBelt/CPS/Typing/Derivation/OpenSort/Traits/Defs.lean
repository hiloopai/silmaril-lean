module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Body.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

/-- Frozen Copy applies to ownership persistence and shared access.
Send transports ownership, and Sync transports sharing. -/
inductive Trait where
  | copy | send | sync

def Trait.holds {GF : BundledGFunctors} [TypeG GF] (trait : Trait) (ty : PackedType GF) : Prop :=
  match trait with
  | .copy => PackedCopy ty
  | .send => Send ty
  | .sync => Sync ty

variable {Γ : List VarSort}

/-- Explicit trait hypotheses on sorted type variables. -/
abbrev TraitContext (Γ : List VarSort) := List (Trait × Var Γ .type)

/-- Interpret only the trait assumptions declared for a type variable. -/
def TraitContext.Satisfied {GF : BundledGFunctors} [TypeG GF]
    (assumptions : TraitContext Γ) (env : Env GF Γ) : Prop :=
  ∀ trait i, (trait, i) ∈ assumptions → trait.holds (env.lookup i).ty

/-- Add only the listed hypotheses for self and weaken ambient
hypotheses under the type binder. -/
def TraitContext.withSelf (ambient : TraitContext Γ) (selfTraits : List Trait) : TraitContext (.type :: Γ) :=
  selfTraits.map (·, Var.here) ++ ambient.map (fun (trait, i) => (trait, Var.there i))

mutual
  /-- Structural trait evidence for the supported open types. Shared
  reference Copy has no pointee premise. Both Send and Sync of a shared
  reference consume pointee Sync. Recursive constructors check their
  body evidence with the indicated hypotheses on the bound type. -/
  inductive HasTrait : {Γ : List VarSort} → TraitContext Γ → Trait → Ty Γ → Prop where
    | var {Γ : List VarSort} {assumptions : TraitContext Γ} {trait : Trait} {i : Var Γ .type} :
        (trait, i) ∈ assumptions → HasTrait assumptions trait (.var i)
    | boolean {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} : HasTrait assumptions trait .boolean
    | integer {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} : HasTrait assumptions trait .integer
    | uninit {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} (width : Nat) :
        HasTrait assumptions trait (.uninit width)
    | function {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} {m n : Nat}
        (args : Types (lfts Γ m) n) (result : Ty (lfts Γ m)) (declared : Edges (.lft :: lfts Γ m)) :
        HasTrait assumptions trait (.function m args result declared)
    | ownedSend {Γ : List VarSort} {assumptions : TraitContext Γ} {allocation : Nat} {ty : Ty Γ} :
        HasTrait assumptions .send ty → HasTrait assumptions .send (.owned allocation ty)
    | ownedSync {Γ : List VarSort} {assumptions : TraitContext Γ} {allocation : Nat} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.owned allocation ty)
    | boxSend {Γ : List VarSort} {assumptions : TraitContext Γ} {ty : Ty Γ} :
        HasTrait assumptions .send ty → HasTrait assumptions .send (.box ty)
    | boxSync {Γ : List VarSort} {assumptions : TraitContext Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.box ty)
    | uniqueSend {Γ : List VarSort} {assumptions : TraitContext Γ} {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .send ty → HasTrait assumptions .send (.unique κ ty)
    | uniqueSync {Γ : List VarSort} {assumptions : TraitContext Γ} {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.unique κ ty)
    | sharedCopy {Γ : List VarSort} {assumptions : TraitContext Γ} (κ : LftTerm Γ) (ty : Ty Γ) :
        HasTrait assumptions .copy (.shared κ ty)
    | sharedSend {Γ : List VarSort} {assumptions : TraitContext Γ} {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .send (.shared κ ty)
    | sharedSync {Γ : List VarSort} {assumptions : TraitContext Γ} {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.shared κ ty)
    | product {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} {n : Nat} {fields : Types Γ n} :
        HaveTrait assumptions trait fields → HasTrait assumptions trait (.product fields)
    | sum {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} {n : Nat} {variants : Types Γ n} :
        HaveTrait assumptions trait variants → HasTrait assumptions trait (.sum variants)

    | recursiveCopy {Γ : List VarSort} {assumptions : TraitContext Γ} {n : Nat}
        {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n} (guard : body.Guarded) :
        HasTrait (assumptions.withSelf [.copy]) .copy (openRecursiveBody parameters body) →
        HasTrait assumptions .copy (.recursiveOpen body guard parameters)
    | recursiveSend {Γ : List VarSort} {assumptions : TraitContext Γ} {n : Nat}
        {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n} (guard : body.Guarded) :
        HasTrait (assumptions.withSelf [.send]) .send (openRecursiveBody parameters body) →
        HasTrait assumptions .send (.recursiveOpen body guard parameters)
    | recursiveSync {Γ : List VarSort} {assumptions : TraitContext Γ} {n : Nat}
        {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n} (guard : body.Guarded) :
        HasTrait (assumptions.withSelf [.sync]) .sync (openRecursiveBody parameters body) →
        HasTrait assumptions .sync (.recursiveOpen body guard parameters)
    | recursiveSendSync {Γ : List VarSort} {assumptions : TraitContext Γ} {n : Nat}
        {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n} (guard : body.Guarded) :
        HasTrait (assumptions.withSelf [.send, .sync]) .send (openRecursiveBody parameters body) →
        HasTrait (assumptions.withSelf [.sync]) .sync (openRecursiveBody parameters body) →
        HasTrait assumptions .send (.recursiveOpen body guard parameters)
    | recursiveData {Γ : List VarSort} {assumptions : TraitContext Γ} {trait : Trait}
        {body : RecursiveBody (LftTerm Γ)} (guard : body.Guarded) :
        HasTrait assumptions trait (.recursiveOpen (.data body) (.data guard) .nil) →
        HasTrait assumptions trait (.recursiveData body guard)

  inductive HaveTrait : {Γ : List VarSort} → TraitContext Γ → Trait → {n : Nat} → Types Γ n → Prop where
    | nil {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} : HaveTrait assumptions trait .nil
    | cons {Γ : List VarSort} {assumptions : TraitContext Γ} {trait} {n : Nat} {ty : Ty Γ} {rest : Types Γ n} :
        HasTrait assumptions trait ty → HaveTrait assumptions trait rest → HaveTrait assumptions trait (.cons ty rest)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
