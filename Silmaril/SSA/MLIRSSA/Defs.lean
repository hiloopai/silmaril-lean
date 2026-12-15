module

public import Silmaril.SSA.IndexedProducts.Defs
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms
public import Silmaril.SSA.MLIR.Institution.Thms

/-! Pure MLIR expressions in Neel Krishnaswami's intrinsic λ_iter.
The operation alphabet retains the full MLIR profile. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution SSA.IndexedProducts

/-- One operand or result packet, in slot order. -/
abbrev packet {B : Type} {n : Nat} (Γ : Fin n → B) : SSA.Ty B :=
  fold .unit .prod (fun i => .base (Γ i))

/-- No splitting of multi-result symbols into unrelated primitives. -/
structure Symbol (S : Signature false) where
  {arity : OpArity false}
  {profile : Profile arity S.Ty}
  op : S.Op profile

def sig (S : Signature false) : SSA.Sig where
  Base := S.Ty
  POp := Symbol S
  EOp := Empty
  psrc o := packet o.profile.operand
  ptrg o := packet o.profile.result
  esrc := Empty.elim
  etrg := Empty.elim

variable {X : SSA.Sig} {Ξ : SSA.Ctx X}

/-- Build a packet using only pure expressions. -/
def gather : {n : Nat} → (Γ : Fin n → X.Base) →
    ((i : Fin n) → SSA.Tm X .pure Ξ (.base (Γ i))) → SSA.Tm X .pure Ξ (packet Γ)
  | 0, _, _ => .unit
  | 1, _, t => t 0
  | _ + 2, Γ, t => .pair (t 0) (gather (fun i => Γ i.succ) (fun i => t i.succ))

/-- Project a slot. A pair elimination binds the second component at index zero. -/
def select : {n : Nat} → (Γ : Fin n → X.Base) → SSA.Tm X .pure Ξ (packet Γ) →
    (i : Fin n) → SSA.Tm X .pure Ξ (.base (Γ i))
  | 0, _, _, i => Fin.elim0 i
  | 1, _, t, i => Fin.cases t (fun j => Fin.elim0 j) i
  | _ + 2, Γ, t, i => Fin.cases (.letpair t (.var (.s .z)))
      (fun j => select (fun k => Γ k.succ) (.letpair t (.var .z)) j) i

variable {S : Signature false} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} {s : S.Ty}

/-- An MLIR expression over one packed input. -/
def term {s : S.Ty} : Term S Γ s → SSA.Tm (sig S) .pure [packet Γ] (.base s)
  | .var i => select (X := sig S) Γ (.var .z) i
  | .app (p := p) o args _ i =>
      select (X := sig S) p.result
        (.pop (S := sig S) ⟨o⟩ (gather p.operand (fun j => term (args j)))) i

def block (b : Block S Γ Δ) : SSA.Tm (sig S) .pure [packet Γ] (packet Δ) :=
  gather Δ (fun i => term (b i))

/-- Syntax itself is a separating model for total regionless operations.
Isolated-region operations would require reifying arbitrary body functions. -/
def termModel (S : Signature false) {n : Nat} (Γ : Fin n → S.Ty) : Model S where
  carrier := Term S Γ
  op o args _ i := .app o args (fun r => Fin.elim0 r) i

end Silmaril.MLIRSSA
