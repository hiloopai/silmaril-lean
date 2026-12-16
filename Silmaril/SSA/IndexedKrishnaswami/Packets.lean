module

public import Silmaril.SSA.IndexedKrishnaswami.Iter
public import Silmaril.SSA.MLIRSSA.Thms

/-!
# Pure regionless MLIR in Neel Krishnaswami's indexed λ_iter

Every instruction consumes and yields a whole ordered packet. Slot selection
is a projection from the result of one pure operation.
-/

@[expose] public section

namespace SSA.Indexed.MLIR

open Silmaril.MLIRSSA (sig packet)
open Silmaril.MLIR.Institution (Term)

/-- Allow a choice of spelling for every packet arity. -/
abbrev Layout (d : Dialect) := (n : Nat) → Form d n

def allIndexed : Layout .indexed := fun _ => .indexed (.inl rfl)

/-- Preserve native spellings at arity zero and two. -/
def mixed : Layout .mixed
  | 0 => .nullary (by decide)
  | 2 => .binary (by decide)
  | _ => .indexed (.inr rfl)

variable {d : Dialect} (layout : Layout d) {S : Silmaril.MLIR.Institution.Signature false}
  {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

def term {s : S.Ty} : Term S Γ s → Expr d (sig S) .pure [packet Γ] (.base s)
  | .var i => .get (S := sig S) (layout _) (fun k => .base (Γ k)) i (.var .z)
  | .app (p := p) o args _ i =>
      .get (S := sig S) (layout _) (fun k => .base (p.result k)) i
        (.pop (S := sig S) ⟨o⟩
          (.tuple (S := sig S) (layout _) (fun k => .base (p.operand k)) (fun j => term (args j))))

def emit (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Expr d (sig S) .pure [packet Γ] (packet Δ) :=
  .tuple (S := sig S) (layout _) (fun k => .base (Δ k)) (fun i => term layout (b i))

end SSA.Indexed.MLIR
