module

public import Silmaril.ProofFormats.Alethe.Defs
public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs

/-! Alethe translation for clause replay with declared rigid equality. -/

@[expose] public section

namespace Silmaril.ProofFormats.Alethe.RigidEquality

open Silmaril.Consequence (Line)
open Silmaril.Consequence.Resolution (Clause)
open Silmaril.Consequence.Resolution.RigidEquality (Declarations Rule)
open Silmaril.Logic.Smt (SE)

/-- The RARE rewrites the backend checks. -/
def rewrites : List String := ["eq-refl"]

/-- The term arguments of a rule, with named terms expanded. -/
def termArgs (step : String) (env : Env) : List Arg → Except AletheError (List SE)
  | [] => pure []
  | .term t :: rest => do return (← expand env t).1 :: (← termArgs step env rest)
  | .string _ :: _ => throw (.badArgs step "a string literal where a term is expected")

/-- The propositional rules and the rigid equality and Boolean equivalence rules of
`Consequence.Resolution.RigidEquality`. The result is untrusted: every step is checked. -/
def elabRule (step rule : String) (args : List Arg) (prems : List Clause) (c : Clause)
    (env : Env) : Except AletheError Rule :=
  match rule, args with
  | "not_symm", [] => pure .notSymm
  | "trans", [] => pure .trans
  | "refl", [] => pure .refl
  | "cong", [] => pure .cong
  | "equiv_pos1", [] => pure .equivPos1
  | "equiv_pos2", [] => pure .equivPos2
  | "evaluate", [] => pure .evaluate
  | "not_symm", _ | "trans", _ | "refl", _ | "cong", _ | "equiv_pos1", _ | "equiv_pos2", _
  | "evaluate", _ => throw (.badArgs step s!"{rule} takes no arguments")
  | "rare_rewrite", .string name :: rest =>
    if name ∈ rewrites then do return .rewrite name (← termArgs step env rest)
    else throw (.unsupportedRule step s!"rare_rewrite {name}")
  | "rare_rewrite", _ => throw (.badArgs step "rare_rewrite needs a rewrite name string first")
  | _, _ => .propositional <$> Alethe.elabRule step rule args prems c env

/-- Translate an Alethe trace against the assertion list supplied by the caller. -/
def readProof (assertions : List SE) (proof : List UInt8) :
    Except AletheError (List (Line Rule Clause)) :=
  Alethe.readProofWith elabRule assertions proof

/-- Read and replay a trace with the caller's fixed declarations and assertions. -/
def checkAssertions (decls : Declarations) (assertions : List SE) (proof : List UInt8) :
    Except AletheError Unit := do
  let lines ← readProof assertions proof
  unless Consequence.Resolution.RigidEquality.finish decls assertions lines do throw .rejected

end Silmaril.ProofFormats.Alethe.RigidEquality
