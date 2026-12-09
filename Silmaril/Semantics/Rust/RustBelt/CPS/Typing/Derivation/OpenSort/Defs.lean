module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Parametric.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Uninit.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime Packed
open Shared.OwnedPointer Shared.UniqueRef

/-- The three sorts of the appendix's variable context Γ. -/
inductive VarSort where
  | val | lft | type

/-- The nearest binder is first. A variable can only select a slot of its sort. -/
inductive Var : List VarSort → VarSort → Type where
  | here {Γ : List VarSort} {s : VarSort} : Var (s :: Γ) s
  | there {Γ : List VarSort} {s binder : VarSort} : Var Γ s → Var (binder :: Γ) s

/-- The new lifetime slots are in the same order as the lifetime vector. -/
def lfts (Γ : List VarSort) : Nat → List VarSort
  | 0 => Γ
  | n + 1 => .lft :: lfts Γ n

inductive Atom (Γ : List VarSort) (s : VarSort) (α : Type) where
  | var : Var Γ s → Atom Γ s α
  | literal : α → Atom Γ s α

abbrev Val (Γ : List VarSort) := Atom Γ .val Value
abbrev LftTerm (Γ : List VarSort) := Atom Γ .lft Lft

variable {Γ : List VarSort} {s : VarSort} {α : Type} {n : Nat}

def Atom.interp (lookup : Var Γ s → α) : Atom Γ s α → α
  | .var i => lookup i
  | .literal a => a

/-- The value grammar of paths uses a sorted value variable or closed
value at its root and the frozen integer offset operator. -/
inductive Path (Γ : List VarSort) where
  | root : Val Γ → Path Γ
  | offset : Path Γ → Int → Path Γ

abbrev Edges (Γ : List VarSort) := List (LftTerm Γ × LftTerm Γ)
abbrev LocalLifetimes (Γ : List VarSort) := List (LftTerm Γ × List (LftTerm Γ))

variable {GF : BundledGFunctors} [TypeG GF]

/-- A semantic type assignment includes its lifetime metadata for FP_wf. -/
structure TypeMeaning (GF : BundledGFunctors) [TypeG GF] where
  ty : PackedType GF
  requirements : RecursiveBody.Requirements

def VarSort.denote (GF : BundledGFunctors) [TypeG GF] : VarSort → Type
  | .val => Value
  | .lft => Lft
  | .type => TypeMeaning GF

structure Env (GF : BundledGFunctors) [TypeG GF] (Γ : List VarSort) where
  lookup {s : VarSort} : Var Γ s → s.denote GF

def Env.empty : Env GF [] := ⟨fun i => nomatch i⟩

def Env.extend (env : Env GF Γ) (a : s.denote GF) : Env GF (s :: Γ) where
  lookup
    | .here => a
    | .there i => env.lookup i

def Env.extendLfts (env : Env GF Γ) : {n : Nat} → Vector Lft n → Env GF (lfts Γ n)
  | 0, _ => env
  | _ + 1, selected => Env.extend (s := .lft) (env.extendLfts selected.tail) selected.head

def Path.interp (env : Env GF Γ) : Path Γ → Expr
  | .root a => (a.interp env.lookup).toExpr
  | .offset p n => .binOp .offset (p.interp env) (.lit (.int n))

def Edges.interp (env : Env GF Γ) (edges : Edges Γ) : ExternalCtx :=
  edges.map (fun (a, b) => (a.interp env.lookup, b.interp env.lookup))

def LocalLifetimes.interp (env : Env GF Γ) (locals : LocalLifetimes Γ) : LocalCtx :=
  locals.map (fun (κ, parents) => (κ.interp env.lookup, parents.map (Atom.interp env.lookup)))

mutual
  /-- Open data and callable expressions. Function arguments and results
  see the ordinary lifetime binders. Only the external edges also see
  the distinguished fresh call lifetime. The recursive data constructor
  uses the existing guarded single-self grammar, with open lifetimes. -/
  inductive Ty : List VarSort → Type where
    | var {Γ : List VarSort} : Var Γ .type → Ty Γ
    | boolean {Γ : List VarSort} : Ty Γ
    | integer {Γ : List VarSort} : Ty Γ
    | uninit {Γ : List VarSort} : Nat → Ty Γ
    | owned {Γ : List VarSort} : Nat → Ty Γ → Ty Γ
    /-- The frozen `box τ` uses the size of the interpreted pointee. -/
    | box {Γ : List VarSort} : Ty Γ → Ty Γ
    | unique {Γ : List VarSort} : LftTerm Γ → Ty Γ → Ty Γ
    | shared {Γ : List VarSort} : LftTerm Γ → Ty Γ → Ty Γ
    | product {Γ : List VarSort} {n : Nat} : Types Γ n → Ty Γ
    | sum {Γ : List VarSort} {n : Nat} : Types Γ n → Ty Γ
    | function {Γ : List VarSort} {n : Nat} (binders : Nat) (args : Types (lfts Γ binders) n)
        (result : Ty (lfts Γ binders)) (declared : Edges (.lft :: lfts Γ binders)) : Ty Γ
    | recursiveData {Γ : List VarSort} (body : RecursiveBody (LftTerm Γ)) (guard : body.Guarded) : Ty Γ
    | recursiveOpen {Γ : List VarSort} {arity : Nat}
        (body : ParametricRecursiveBody (LftTerm Γ) arity) (guard : body.Guarded)
        (parameters : Types Γ arity) : Ty Γ

  inductive Types : List VarSort → Nat → Type where
    | nil {Γ : List VarSort} : Types Γ 0
    | cons {Γ : List VarSort} {n : Nat} : Ty Γ → Types Γ n → Types Γ (n + 1)
end

def TypeMeaning.withoutRequirements (ty : PackedType GF) : TypeMeaning GF := ⟨ty, ⟨[], []⟩⟩

def TypeMeaning.borrowed (κ : Lft) (ty : PackedType GF) (pointee : TypeMeaning GF) : TypeMeaning GF :=
  ⟨ty, ⟨[κ], pointee.requirements.external ++ pointee.requirements.lifetimes.map (κ, ·)⟩⟩

def aggregateRequirements (fields : List (TypeMeaning GF)) : RecursiveBody.Requirements :=
  ⟨fields.flatMap (·.requirements.lifetimes), fields.flatMap (·.requirements.external)⟩

/-- Frozen FP_wf, preserving declared edge order, input order, and
the generated call-to-input and call-to-result obligations. -/
def functionParams (declared : Lft → ExternalCtx) (args : Vector (TypeMeaning GF) n)
    (result : TypeMeaning GF) : FunctionParams GF n :=
  let inputs := aggregateRequirements args.toList
  let output := result.requirements
  ⟨fun call => declared call ++ inputs.external ++ inputs.lifetimes.map (call, ·) ++
      output.external ++ output.lifetimes.map (call, ·), args.map (·.ty), result.ty⟩

def TypeMeaning.wf (meaning : TypeMeaning GF) : TyWf meaning.ty :=
  ⟨meaning.requirements.lifetimes, meaning.requirements.external⟩

def Env.resolveLft (env : Env GF Γ) (κ : LftTerm Γ) : Lft := κ.interp env.lookup

/-- Close the lifetime atoms before constructing the existing guarded
data fixed point. The reserved self occurrence is preserved by mapLifetime. -/
noncomputable def recursiveMeaning (body : RecursiveBody Lft) (guard : body.Guarded) :
    TypeMeaning GF := ⟨body.fixed guard, body.fixedRequirements⟩

/-- The selected outer types and their metadata are fixed for both the
semantic fixed point and the two passes of its well-formedness witness. -/
noncomputable def recursiveOpenMeaning {arity : Nat} (body : ParametricRecursiveBody Lft arity)
    (guard : body.Guarded) (parameters : Vector (TypeMeaning GF) arity) : TypeMeaning GF :=
  ⟨body.fixed guard (fun i => (parameters.get i).ty),
    body.fixedRequirements (fun i => (parameters.get i).requirements)⟩

mutual
  noncomputable def Ty.interp {Γ : List VarSort} (ty : Ty Γ) (env : Env GF Γ) : TypeMeaning GF :=
    match ty with
    | .var i => env.lookup i
    | .boolean => .withoutRequirements boolPacked
    | .integer => .withoutRequirements intPacked
    | .uninit width => .withoutRequirements (packedUninit width)
    | .owned allocation pointee =>
      let inner := pointee.interp env
      ⟨packedOwnPtr allocation inner.ty, inner.requirements⟩
    | .box pointee =>
      let inner := pointee.interp env
      ⟨Shared.OwnedPointer.packedBox inner.ty, inner.requirements⟩
    | .unique κ pointee =>
      let inner := pointee.interp env
      let lifetime := env.resolveLft κ
      .borrowed lifetime (packedUniqueRef lifetime inner.ty) inner
    | .shared κ pointee =>
      let inner := pointee.interp env
      let lifetime := env.resolveLft κ
      .borrowed lifetime (sharedRef lifetime inner.ty) inner
    | .product fields =>
      let meanings := (fields.interp env).toList
      ⟨packedProduct (meanings.map (·.ty)), aggregateRequirements meanings⟩
    | .sum variants =>
      let meanings := (variants.interp env).toList
      ⟨packedSum (meanings.map (·.ty)), aggregateRequirements meanings⟩
    | .function binders args result declared =>
      .withoutRequirements (packedFunction (fun locals : Vector Lft binders =>
        let extended : Env GF (lfts Γ binders) := env.extendLfts locals
        functionParams (fun call => declared.interp (extended.extend (s := .lft) call))
          (args.interp extended) (result.interp extended)))
    | .recursiveData body guard =>
      recursiveMeaning (body.mapLifetime env.resolveLft) (RecursiveBody.mapLifetime_guarded _ guard)
    | .recursiveOpen body guard parameters =>
      recursiveOpenMeaning (body.mapLifetime env.resolveLft)
        (ParametricRecursiveBody.mapLifetime_guarded _ guard) (parameters.interp env)

  noncomputable def Types.interp {Γ : List VarSort} {n : Nat} (types : Types Γ n) (env : Env GF Γ) : Vector (TypeMeaning GF) n :=
    match types with
    | .nil => #v[]
    | .cons ty rest => (#v[ty.interp env] ++ rest.interp env).cast (Nat.add_comm 1 _)
end

noncomputable def recursiveBodyMeaning {arity : Nat} (body : ParametricRecursiveBody Lft arity)
    (parameters : Vector (TypeMeaning GF) arity) (self : TypeMeaning GF) : TypeMeaning GF :=
  ⟨ParametricRecursiveBody.interp (fun i => (parameters.get i).ty) self.ty body,
    body.requirements (fun i => (parameters.get i).requirements) self.requirements⟩

/-- Interpret a body under an explicit nearest type slot for recursive
self. Its parameter types and lifetime atoms use the surrounding environment. -/
noncomputable def recursiveBodyAt {arity : Nat} (body : ParametricRecursiveBody (LftTerm Γ) arity)
    (parameters : Types Γ arity) (env : Env GF (.type :: Γ)) : TypeMeaning GF :=
  let ambient : Env GF Γ := ⟨fun i => env.lookup (.there i)⟩
  let selected := parameters.interp ambient
  let self := env.lookup (.here (s := .type))
  recursiveBodyMeaning (body.mapLifetime ambient.resolveLft) selected self

/-- Hasty and blocked entries retain the frozen path and ownership interpretation. -/
inductive Resource (Γ : List VarSort) where
  | hasty : Path Γ → Ty Γ → Resource Γ
  | blocked : Path Γ → LftTerm Γ → Ty Γ → Resource Γ

noncomputable def Resource.interp (env : Env GF Γ) : Resource Γ → TypeCtxEntry GF
  | .hasty p ty => .hasty (p.interp env) (ty.interp env).ty.own
  | .blocked p κ ty => .blocked (p.interp env) (env.resolveLft κ) (ty.interp env).ty.own

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
