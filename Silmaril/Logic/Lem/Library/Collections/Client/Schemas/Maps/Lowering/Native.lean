module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer

/-! # Ground terms for entrywise and ordinary quantification in the target vocabulary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native
open Core Standard.VerifiedTargets.Emitted
local infixr:60 " ⇒ " => Ty.arr

structure Instance where
  key : Ty 0
  val : Ty 0
  map : Ty 0

variable (s : Instance)
abbrev Instance.pred := predTy s.key s.val
abbrev Instance.pair := s.key.prod s.val
abbrev Instance.set := s.pair ⇒ .bool
abbrev Instance.fn := s.pred ⇒ s.map ⇒ .bool

/-- Ground instances of native operations. Isabelle's input abbreviations
expand into bounded quantifiers on the graph. There is no Map.all slot. -/
inductive Op where
  | fevery | uncurry | ball | bex | graph | eqGraph | neg | conj | disj
  | empty | fupdate | update | pair | zero | suc
  deriving DecidableEq, Repr

abbrev ty : Op → Ty 0
  | .fevery => s.set ⇒ s.map ⇒ .bool
  | .uncurry => s.pred ⇒ s.set
  | .ball | .bex => s.set ⇒ s.set ⇒ .bool
  | .graph => s.map ⇒ s.set
  | .eqGraph => s.set ⇒ s.set ⇒ .bool
  | .neg => .bool ⇒ .bool
  | .conj | .disj => .bool ⇒ .bool ⇒ .bool
  | .empty => s.map
  | .fupdate => s.map ⇒ s.pair ⇒ s.map
  | .update => s.key ⇒ s.val ⇒ s.map ⇒ s.map
  | .pair => s.key ⇒ s.val ⇒ s.pair
  | .zero => .nat
  | .suc => .nat ⇒ .nat

abbrev F := Ground.fragment (ty s)
abbrev Value (D : TypeModel) := @Val 0 D Fin.elim0

/-- A finite table and a partial function may represent the same graph
without a bijection between the two entire map carriers. -/
structure Tables (D : TypeModel) where
  read : Value D s.map → Map.Table (Value D s.key) (Value D s.val)
  empty : Value D s.map
  update : Value D s.key → Value D s.val → Value D s.map → Value D s.map

variable {s} {D : TypeModel} (B : Tables s D)
open Classical in
noncomputable def meaning : (x : Op) → Value D (ty s x)
  | .fevery => fun p m => decide (∀ u ∈ Map.graph (B.read m), p u = true)
  | .uncurry => fun p u => p u.1 u.2
  | .ball => fun g p => decide (∀ u, g u = true → p u = true)
  | .bex => fun g p => decide (∃ u, g u = true ∧ p u = true)
  | .graph => fun m u => decide (u ∈ Map.graph (B.read m))
  | .eqGraph => fun g h => decide (g = h)
  | .neg => Bool.not
  | .conj => Bool.and
  | .disj => Bool.or
  | .empty => B.empty
  | .fupdate => fun m u => B.update u.1 u.2 m
  | .update => B.update
  | .pair => Prod.mk
  | .zero => (0 : Nat)
  | .suc => Nat.succ

noncomputable def model : @Model D (F s)
  | _, .op x, δ => (show (Fin.elim0 : TyEnv 0) = δ from Subsingleton.elim _ _) ▸ meaning B x

variable (s) {d : Nat} {Γ : Ctx 0 d}

def atom (x : Op) : Term (F s) Γ (ty s x) :=
  Library.Lists.Inline.Literal.ident (ty s x) (.op x)

abbrev args := (Ctx.push Fin.elim0 s.pred).push s.map

def entry (isa : Bool) (q : Quant) : Term (F s) (args s) .bool :=
  let p : Term (F s) (args s) s.set := .app (atom s .uncurry) (.var 1)
  let g : Term (F s) (args s) s.set := .app (atom s .graph) (.var 0)
  match isa, q with
  | true, .all => lem_app% (atom s .ball) [g, p]
  | true, .any => lem_app% (atom s .bex) [g, p]
  | false, .all => lem_app% (atom s .fevery) [p, .var 0]
  | false, .any =>
    let np : Term (F s) (args s) s.pred :=
      .lam (.lam (.app (atom s .neg) (lem_app% (Term.var 3) [.var 1, .var 0])))
    .app (atom s .neg) (lem_app% (atom s .fevery) [.app (atom s .uncurry) np, .var 0])

/-- Test all pairs for graph membership by extensional equality with the constantly true predicate. -/
def full : Term (F s) (args s) .bool :=
  lem_app% (atom s .eqGraph) [.app (atom s .graph) (.var 0), .lam (.bool true)]

inductive Reading where
  | entrywise | corrected
  deriving DecidableEq, Repr

def lower (isa : Bool) (r : Reading) (q : Quant) : Closed (F s) s.fn :=
  let v := entry s isa q
  .lam (.lam (match r, q with
    | .entrywise, _ => v
    | .corrected, .all => lem_app% (atom s .conj) [v, full s]
    | .corrected, .any => lem_app% (atom s .disj) [v, .app (atom s .neg) (full s)]))

variable {s}
noncomputable abbrev eval {a : Ty 0} (v : Closed (F s) a) := @Term.value _ D _ _ (model B) v Fin.elim0

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Native
