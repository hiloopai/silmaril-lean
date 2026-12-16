module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Locals.Defs
public import Silmaril.SSA.SimpleProfiles.Nominal.Views

/-! Whole-function typing of native ordered MLIR. Each function uses the
original simple profile, including the checked cells and allowed calls,
in either local-type view. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles.Nominal (Schema Kind Op)
open Silmaril.SSA.SQLite.CallsABI.Nominal (View LocalTy Sig)
open Arith (Width Rhs)
open Silmaril.MLIR.Pure (Operands)

abbrev Scope := List LocalTy
abbrev Tags (L : List Width → Type) := ∀ ws, L ws → Scope

def projectScope (ts : Scope) : Scope := ts.map LocalTy.voidPtr

def projectTags {L} (tags : Tags L) : Tags L := fun ws l => projectScope (tags ws l)

def atoms (v : View) (ts : Sorts) : Scope := ts.map fun t => .atom (v.ty t)

variable {s : Schema} {k : Kind} {L : List Width → Type} {Γ Δ : List Width}

/-- Original memory and call prototypes. Operation identities contain
the cell path and layout or the caller's permitted site. -/
def prototype : Op s k → Sig
  | .read c => ⟨[c.ptr.sort.val], some c.value.val⟩
  | .write c => ⟨[c.ptr.sort.val, c.value.val], none⟩
  | .first f => ⟨[f.parent.sort.val], some f.child.sort.val⟩
  | .invoke site => site.decl.sig

/-- Require one permitted sort of the right width per slot. The scalar
runner has no slot for a by-value record. -/
def ScopeOK (s : Schema) (predicates : Bool) (v : View) (ws : List Width) (ts : Scope) : Prop :=
  (∀ t ∈ ts, { s.locals with allowI1 := predicates }.allows v t) ∧
    ts.map Locals.storage = ws.map some
  deriving Decidable

/-- Does the source dialect cover all MLIR types, layouts and calls?
Only the projected entry signatures must agree. This cannot justify a cast. -/
def SourceFits (s : Schema) (predicates : Bool)
    (d : SSA.SQLite.CallsABI.Nominal.Dialect) (v : View) : Prop :=
  s.spec.self.voidPtr = d.body.self.voidPtr ∧ s.spec.calls = d.body.calls ∧
    (predicates = true → d.allowI1 = true) ∧
    (∀ t ∈ (v.body s.spec).types, t ∈ (v.body d.body).types) ∧
    (∀ r ∈ s.records, r ∈ d.layouts)
  deriving Decidable

def Selects (ts : Scope) (xs : Operands Γ Δ) (want : Scope) : Prop :=
  (Locals.indices xs).map (fun i => ts[i]?) = want.map some
  deriving Decidable

/-- ScopeOK checks the actual width. Widths outside this set fail. -/
def integer : Nat → LocalTy
  | 1 => .i1
  | 8 => .atom .i8
  | 16 => .atom .i16
  | 32 => .atom .i32
  | _ => .atom .i64

def isData : Option LocalTy → Bool
  | some (.atom (.ptr _)) => true
  | _ => false

def numericArgs {w} : Rhs Γ w → List Nat
  | .constant _ => []
  | .binary _ a b => [a.index, b.index]

/-- Enumerate new local values in definition order, including unused replies. -/
def bindings (v : View) : {Γ Δ : List Width} → Body (s.opaque k) Γ Δ → Scope
  | _, _, .yield _ => []
  | _, _, .arith (w := w) _ rest => integer w.val :: bindings v rest
  | _, _, .mask (w := w) _ _ rest => integer w.val :: bindings v rest
  | _, _, .isNull _ rest => .i1 :: bindings v rest
  | _, _, .effect op _ rest => atoms v (prototype op).result.toList ++ bindings v rest

/-- Check even dead bindings. Raw integer operations cannot manufacture
pointer sorts. Only a profile effect can introduce a new pointer. -/
def bodyOK (predicates : Bool) (v : View) (ts out : Scope) :
    {Γ Δ : List Width} → Body (s.opaque k) Γ Δ → Bool
  | _, _, .yield xs => decide (Selects ts xs out)
  | _, _, .arith (w := w) rhs next =>
      let t := integer w.val
      decide (ScopeOK s predicates v [w] [t] ∧ ∀ i ∈ numericArgs rhs, ts[i]? = some t) &&
        bodyOK predicates v (t :: ts) out next
  | _, _, .mask (w := w) x _ next =>
      let t := integer w.val
      decide (ScopeOK s predicates v [w] [t] ∧ ts[x.index]? = some t) &&
        bodyOK predicates v (t :: ts) out next
  | _, _, .isNull p next =>
      predicates && isData ts[p.index]? && bodyOK predicates v (.i1 :: ts) out next
  | _, _, .effect op xs next =>
      let sig := prototype op
      let reply := atoms v sig.result.toList
      decide (Selects ts xs (atoms v sig.params) ∧
        ScopeOK s predicates v (results (Op.bits op).result) reply) &&
        bodyOK predicates v (reply ++ ts) out next

def edgeOK (params : Tags L) (ts : Scope) (e : CF.Edge L Γ) : Prop :=
  Selects ts e.args (params _ e.label)
  deriving Decidable

def termOK (params : Tags L) (ts ret : Scope) : CF.Terminator L Δ Γ → Bool
  | .br e => decide (edgeOK params ts e)
  | .condBr p a b => decide (ts[p.index]? = some .i1 ∧ edgeOK params ts a ∧ edgeOK params ts b)
  | .ret xs => decide (Selects ts xs ret)

abbrev inputs (s : Schema) := slots s.spec.self.sig.params
abbrev outputs (s : Schema) := results s.spec.self.sig.erase.result

/-- The successor arguments precede the invariant input slots in ordered CF. -/
def BlockOK (predicates : Bool) (v : View) (params : Tags L) (ts out : Scope)
    (b : CF.Ordered.Block (Body (s.opaque k)) L Γ (outputs s)) : Prop :=
  ScopeOK s predicates v Γ ts ∧ ScopeOK s predicates v b.outs out ∧
    bodyOK predicates v ts out b.body ∧
    termOK params out (atoms v s.spec.self.sig.result.toList) b.terminator
  deriving Decidable

/-- The proof for every label checks all blocks, including unreachable ones.
No termination or well-behaved external handler is assumed. -/
structure Function (s : Schema) (k : Kind) (predicates : Bool) (v : View)
    (L : List Width → Type) where
  wellFormed : s.WF
  code : CF.Ordered.Cfg (Body (s.opaque k)) L (inputs s) (outputs s)
  params : Tags L
  entryOut : Scope
  blockOut : Tags L
  entry : BlockOK predicates v params (atoms v s.spec.self.sig.params) entryOut code.entry
  blocks : ∀ {args} (l : L args),
    BlockOK predicates v params (params _ l ++ atoms v s.spec.self.sig.params) (blockOut _ l) (code.block l)

end Silmaril.MLIR.SQLite.Nominal.Functions
