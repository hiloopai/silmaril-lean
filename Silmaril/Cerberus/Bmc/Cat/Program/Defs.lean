module

public import Silmaril.Cerberus.Bmc.Cat.Defs

/-! Binding preparation, name resolution and observations over a finite CAT environment. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat

def allEvents : SetExpr := .base .u

def BaseRel.bounds (p : BaseRel) : SetExpr × SetExpr :=
  let r := SetExpr.base .r
  let w := SetExpr.base .w
  let m := SetExpr.base .m
  let sc := SetExpr.base .sc
  match p with
  | .rf | .rfi | .rfe => (w, r)
  | .rfInv => (r, w)
  | .co => (w, w)
  | .loc | .poLoc | .atomicloc | .nonatomicloc => (m, m)
  | .scClk => (sc, sc)
  | .addr | .data | .ctrl => (r, m)
  | .crit => (.base .rcuLock, .base .rcuUnlock)
  | _ => (allEvents, allEvents)

def SimpleExpr.bounds {α : Type} : SimpleExpr α → SetExpr × SetExpr
  | .prim p => p.bounds
  | .ref _ | .optional _ => (allEvents, allEvents)
  | .inv e => e.bounds.swap
  | .union l r => (.union l.bounds.1 r.bounds.1, .union l.bounds.2 r.bounds.2)
  | .inter l r => (.inter l.bounds.1 r.bounds.1, .inter l.bounds.2 r.bounds.2)
  | .seq l r => (l.bounds.1, r.bounds.2)
  | .diff l _ => l.bounds
  | .identity s => (s, s)
  | .prod l r => (l, r)

def SimpleExpr.stripHead {α : Type} : SimpleExpr α → SimpleExpr α
  | .seq (.identity _) r => r
  | .seq l r => .seq l.stripHead r
  | e => e

def SimpleExpr.stripTail {α : Type} : SimpleExpr α → SimpleExpr α
  | .seq l (.identity _) => l
  | .seq l r => .seq l r.stripTail
  | e => e

/-- The CAT loader computes static endpoint filters before running the two
strip passes. These are the actual passes, not a general simplifier. -/
def Expr.prepare {α : Type} (e : Expr α) : (SetExpr × SetExpr) × Expr α :=
  match e with
  | .simple s => (s.bounds, .simple s.stripHead.stripTail)
  | .plus _ | .star _ => ((allEvents, allEvents), e)

/-- Interpret the prepared binding on its endpoint filters and set every other
cell to false. Pinned `GenericModel.mk_assertion` also emits false on the
complement: `not_related candidates model.prod_actions find_rel` filters its
*second* list, using pair membership (by action IDs) in the first. -/
def Expr.evalBinding {n : Nat} {α : Type} (e : Expr α) (η : Env n)
    (ρ : α → Matrix n) : Matrix n :=
  let ((hd, tl), body) := e.prepare
  let raw := body.eval η ρ
  tabulate fun a b => hd.eval η a && tl.eval η b && raw a b

inductive Error where
  | unknownName (name : Name)
  | duplicateBinding (name : Name)
  | missingHb
  | reservedName
  deriving DecidableEq, Repr

abbrev Bindings (n : Nat) := List (Name × Matrix n)

def Bindings.require {n : Nat} (bindings : Bindings n) (name : Name) :
    Except Error (Matrix n) :=
  match bindings.lookup name with
  | some r => .ok r
  | none => .error (.unknownName name)

def SimpleExpr.resolve {n : Nat} (bindings : Bindings n) :
    SimpleExpr Name → Except Error (SimpleExpr (Matrix n))
  | .prim p => pure (.prim p)
  | .ref name => return .ref (← bindings.require name)
  | .inv e => return .inv (← e.resolve bindings)
  | .union l r => return .union (← l.resolve bindings) (← r.resolve bindings)
  | .inter l r => return .inter (← l.resolve bindings) (← r.resolve bindings)
  | .seq l r => return .seq (← l.resolve bindings) (← r.resolve bindings)
  | .diff l r => return .diff (← l.resolve bindings) (← r.resolve bindings)
  | .identity s => pure (.identity s)
  | .prod l r => pure (.prod l r)
  | .optional e => return .optional (← e.resolve bindings)

def Expr.resolve {n : Nat} (e : Expr Name) (bindings : Bindings n) :
    Except Error (Expr (Matrix n)) := do
  match e with
  | .simple e => return .simple (← e.resolve bindings)
  | .plus e => return .plus (← e.resolve bindings)
  | .star e => return .star (← e.resolve bindings)

/-- Evaluate declarations in dependency order. Forward references and explicit
recursive lets are outside this executable fragment. -/
def Program.evalBindings {n : Nat} (p : Program) (η : Env n) : Except Error (Bindings n) := do
  let bindings ← p.bindings.foldlM (init := []) fun bindings b => do
    if b.name == .ordinary "__bmc_hb" then throw .reservedName
    if (bindings.lookup b.name).isSome then throw (.duplicateBinding b.name)
    let body ← b.body.resolve bindings
    return (b.name, body.evalBinding η id) :: bindings
  if (bindings.lookup .hb).isNone then throw .missingHb
  return bindings

structure Report (n : Nat) where
  checks : List (Option String × Bool)
  /-- Witness pairs of each `undefined_unless empty` observation, even if a check failed. -/
  ub : List (String × List (Fin n × Fin n))
  outputs : List (Output × List (Fin n × Fin n))
  hb : Matrix n

def Report.consistent {n : Nat} (r : Report n) : Bool := r.checks.all Prod.snd

def Report.raceFree {n : Nat} (r : Report n) : Bool := r.ub.all (fun entry => entry.2.isEmpty)

def Env.observe {n : Nat} (η : Env n) (r : Matrix n) : List (Fin n × Fin n) :=
  let events := (vertices n).filter fun a => η.active a && η.visible a
  events.flatMap fun a => (events.filter (r a)).map fun b => (a, b)

/-- Run ordinary checks independently of UB extraction and diagnostic outputs.
Each acyclicity check is independent: upstream creates a fresh clock even if
its label is reused. -/
def Program.run {n : Nat} (p : Program) (η : Env n) : Except Error (Report n) := do
  let bindings ← p.evalBindings η
  let hb ← bindings.require .hb
  let checks ← p.constraints.mapM fun c => do
    let body ← c.body.resolve bindings
    return (c.label, c.kind.test ((body.eval η id).guard η.active))
  let ub ← p.undefinedUnlessEmpty.mapM fun name => do
    let r ← bindings.require (.ordinary name)
    return (name, η.observe r)
  let outputs ← p.outputs.mapM fun output => do
    let r ← match output with
      | .prim p => pure (η.baseRel p)
      | .ref name => bindings.require name
    return (output, η.observe r)
  return { checks, ub, outputs, hb }

end Silmaril.Cerberus.Bmc.Cat
