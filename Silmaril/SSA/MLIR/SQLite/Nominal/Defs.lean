module

public import Silmaril.SSA.MLIR.SQLite.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Defs

/-! Check exact operand tags at the MLIR-to-ABI boundary. A declaration
alone cannot distinguish two pointer-typed SSA operands after erasure. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.Nominal

open Silmaril.SSA.SQLite
open CallsABI.Nominal (Site)
open MLIR.Pure (Operands)
open Arith (Env Width)

abbrev Sorts := List CallsABI.Nominal.Ty

def slots (ts : Sorts) : List Width :=
  (ts.map CallsABI.Nominal.Ty.erase).map width

/-- Check the original sort at each de Bruijn index, in operand order.
Repeated, reordered and unused slots are allowed. -/
def selected (scope : Sorts) : {ws : List Width} →
    Operands (slots scope) ws → List (Option CallsABI.Nominal.Ty)
  | _, .nil => []
  | _, .cons x xs => scope[x.index]? :: selected scope xs

/-- Evidence for an effect instruction at a particular typed local scope. -/
structure Request (b : CallsABI.Nominal.Body) (scope : Sorts) where
  site : Site b
  operands : Operands (slots scope) (slots site.decl.sig.params)
  permitted : ∀ t ∈ scope, t ∈ b.types
  checked : selected scope operands = site.decl.sig.params.map some

def request? (b : CallsABI.Nominal.Body) (scope : Sorts) (callee : CallsABI.Nominal.Decl)
    (xs : Operands (slots scope) (slots callee.sig.params)) : Option (Request b scope) :=
  if ok : CallsABI.Nominal.Admits b callee ∧ (∀ t ∈ scope, t ∈ b.types) ∧
      selected scope xs = callee.sig.params.map some then
    some ⟨⟨callee, ok.1⟩, xs, ok.2.1, ok.2.2⟩
  else none

def values : (ts : Sorts) → Env (slots ts) → CallsABI.Nominal.Vals ts
  | [], _ => ()
  | _ :: ts, .cons v vs => (⟨v⟩, values ts vs)

variable {b : CallsABI.Nominal.Body} {scope : Sorts}

def Request.arguments (c : Request b scope) (env : Env (slots scope)) : c.site.decl.sig.Args :=
  values c.site.decl.sig.params (c.operands.eval env)

/-- Retain the reply for the next MLIR instructions. The continuation
uses the width representation, and further tagged calls need their own checks. -/
def Request.emit {Δ} (c : Request b scope)
    (next : Body (Silmaril.SSA.SimpleProfiles.wrappers b.eraseEnv)
      (results c.site.erase.decl.sig.result ++ slots scope) Δ) :
    Body (Silmaril.SSA.SimpleProfiles.wrappers b.eraseEnv) (slots scope) Δ :=
  .effect c.site.erase c.operands next

/-- Use only the checked scope and site when lowering the call. -/
def Request.discard (c : Request b scope) :=
  SQLite.discard (Γ := slots scope) c.site.erase c.operands

end Silmaril.MLIR.SQLite.Nominal
