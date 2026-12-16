module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Defs

/-! MLIR operand admission for the shared per-function local dialect.
Both views retain the original effect identity. An i1 branch predicate
can be in scope without becoming an ABI parameter. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.Nominal.Locals

open Silmaril.SSA.SQLite.CallsABI.Nominal (Dialect View Site LocalTy)
open Silmaril.SSA.SimpleProfiles (wrappers)
open Silmaril.MLIR.Pure (Operands)
open Arith (Width)

/-- Ordered CF stores scalar bits. A by-value record cannot occupy
a scalar slot. A pointer to one is an ordinary nominal atom. -/
def storage : LocalTy → Option Width
  | .i1 => some MLIR.Pure.i1
  | .atom t => some (width t.erase)
  | .record _ => none

def indices {Γ : List Width} : {Δ : List Width} → Operands Γ Δ → List Nat
  | _, .nil => []
  | _, .cons x xs => x.index :: indices xs

/-- Check the enclosing scope as well as every selected callee operand.
In both views the site comes from the original caller's allowlist. -/
def Fits {Γ} (d : Dialect) (v : View) (scope : List LocalTy) (site : Site d.body)
    (xs : Operands Γ (slots site.decl.sig.params)) : Prop :=
  d.WF ∧ (∀ t ∈ scope, d.allows v t) ∧ scope.map storage = Γ.map some ∧
    (indices xs).map (fun i => scope[i]?) =
      site.decl.sig.params.map (fun t => some (.atom (v.ty t)))
  deriving Decidable

/-- Check before lowering to a width-based block. The void-pointer view
alone cannot establish the original pointee tags. -/
def emit? {Γ Δ} (d : Dialect) (v : View) (scope : List LocalTy) (site : Site d.body)
    (xs : Operands Γ (slots site.decl.sig.params))
    (next : Body (wrappers d.body.eraseEnv) (results site.erase.decl.sig.result ++ Γ) Δ) :
    Option (Body (wrappers d.body.eraseEnv) Γ Δ) :=
  if Fits d v scope site xs then some (.effect site.erase xs next) else none

end Silmaril.MLIR.SQLite.Nominal.Locals
