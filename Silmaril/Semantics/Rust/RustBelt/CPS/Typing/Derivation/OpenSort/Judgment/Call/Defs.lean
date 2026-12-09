module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

/-- Simultaneously select the bound lifetimes in vector order, leaving
the surrounding mixed environment in scope. -/
def Substitution.selectLfts {Γ : List VarSort} :
    {m : Nat} → Vector (LftTerm Γ) m → {s : VarSort} → Var (lfts Γ m) s → Term Γ s
  | 0, _, s, i => Term.var s i
  | _ + 1, choices, _, .here => choices.head
  | _ + 1, choices, _, .there i => selectLfts choices.tail i

/-- The signature components of `Ty.function`. The fresh call lifetime
occurs only in the external context, above the ordinary lifetime binders. -/
structure CallSignature (Γ : List VarSort) (lifetimes arity : Nat) where
  args : Types (lfts Γ lifetimes) arity
  result : Ty (lfts Γ lifetimes)
  declared : Edges (.lft :: lfts Γ lifetimes)

def CallSignature.type (signature : CallSignature Γ m n) : Ty Γ :=
  .function m signature.args signature.result signature.declared

def CallSignature.subst (signature : CallSignature Γ m n) (σ : Substitution Γ Δ) :
    CallSignature Δ m n :=
  let lifted : Substitution (lfts Γ m) (lfts Δ m) := σ.liftLfts m
  ⟨signature.args.subst lifted, signature.result.subst lifted,
    signature.declared.replace (Substitution.lift lifted .lft)⟩

/-- Interpret exactly the same `FP_wf` family as the callable's ownership. -/
noncomputable def CallSignature.interp (signature : CallSignature Γ m n) (env : Env GF Γ)
    (selected : Vector Lft m) : FunctionParams GF n :=
  let extended := env.extendLfts selected
  functionParams (fun fresh => signature.declared.interp (extended.extend (s := .lft) fresh))
    (signature.args.interp extended) (signature.result.interp extended)

def Types.toList {Γ : List VarSort} {n : Nat} : Types Γ n → List (Ty Γ)
  | .nil => []
  | .cons ty rest => ty :: rest.toList

/-- Static inputs and result use one selection and match the raw call's
arity. No fresh-call lifetime is in scope in either. -/
def CallSignature.inputs (signature : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) (paths : Vector (Path Γ) n) : Resources Γ :=
  paths.toList.zipWith (fun p ty => .hasty p (.box ty))
    (signature.args.subst (Substitution.selectLfts selected)).toList

def CallSignature.specializeResult (signature : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) : Ty Γ :=
  signature.result.subst (Substitution.selectLfts selected)

/-- The callee expression, arguments and the already live return target
are the runtime operands. Lifetime specialization is erased. -/
structure CallSite (Γ : List VarSort) (lifetimes arity : Nat) where
  callee : Path Γ
  args : Vector (Path Γ) arity
  target : Val Γ
  selected : Vector (LftTerm Γ) lifetimes

def CallSite.code (site : CallSite Γ m n) : Code Γ :=
  .call site.callee site.args site.target

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
