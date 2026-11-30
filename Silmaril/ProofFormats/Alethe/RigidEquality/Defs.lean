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

/-- The existing propositional rules and Alethe's unit disequality symmetry rule. -/
def elabRule (step rule : String) (args : List SE) (prems : List Clause) (c : Clause)
    (env : Env) : Except AletheError Rule :=
  if rule = "not_symm" then
    if args.isEmpty then pure .notSymm else throw (.badArgs step "not_symm takes no arguments")
  else .propositional <$> Alethe.elabRule step rule args prems c env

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
