module

public import Silmaril.Cerberus.Bmc.CoreSingleInput.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Logic.BoolDomain.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreSingleInput.Smt

open Core Preexec Core.Dynamics
open Silmaril.Logic (boolDomain)

/-- Compile the exhaustive domain of the generated carrier after checked
scoped lowering. Action metadata remains a caller input. -/
def lowerScript {M : MemoryModel} {a : Type}
    (leaf : CoreAdapter.Path → Core.Action M a BaseType Sym → Option CoreAdapter.Leaf)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates)
    (metadata : (p : Preexecution (Fin 1 → Bool)) → PreexecSmt.Metadata p) :
    Option Silmaril.Logic.Smt.Script :=
  (lower leaf e deps).map fun (_, p) => PreexecSmt.FiniteValuations.script (metadata p) (boolDomain 1)

/-- The observation of the input and bound values before and after the local
concrete let step. This is not a whole Core execution relation. -/
def ConcretePair (input bound : Sym) (ann symAnn patAnn : List Annot)
    (file : Program) (fuel : Nat) (a b : Bool) : Prop :=
  ∃ (env : Env) (value : Val) (bs : Bindings),
    env.lookup input = some (boolean a) ∧
    evalUpdate ∅ fuel file (.mk ann () (.not (.mk symAnn () (.sym input)))) env = .ok value ∧
    matchPattern (.mk patAnn (.base (some bound, .boolean))) value = some bs ∧
    (extendEnv bs env).lookup input = some (boolean a) ∧
    (extendEnv bs env).lookup bound = some (boolean b)

/-- Typed let form admitted by the one-input adapter. -/
def negatedLet {M : MemoryModel} {a : Type} (input bound : Sym)
    (letAnn rhsAnn symAnn patAnn : List Annot) (body : Expr M a BaseType Sym) : Expr M a BaseType Sym :=
  .mk letAnn (.let_ (.mk patAnn (.base (some bound, .boolean)))
    (.mk rhsAnn .boolean (.not (.mk symAnn .boolean (.sym input)))) body)

end Silmaril.Cerberus.Bmc.CoreSingleInput.Smt
