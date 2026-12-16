module

public import Silmaril.SSA.IndexedKrishnaswami.Packets

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed
open Silmaril.MLIRSSA (sig packet select gather)

variable {X : Sig} {Ξ : Ctx X}

theorem tuple_gather : ∀ {n} (A : Fin n → X.Base) (x : ∀ i, Tm X .pure Ξ (.base (A i))),
    Iter.tuple (fun i => .base (A i)) x = gather A x
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, A, x => congrArg (Tm.pair (x 0)) (tuple_gather (fun i => A i.succ) (fun i => x i.succ))

theorem get_select : ∀ {n} (A : Fin n → X.Base) (v : Tm X .pure Ξ (packet A)) (i : Fin n),
    Iter.get (fun j => .base (A j)) i v = select A v i
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, i => Fin.cases rfl (fun j => Fin.elim0 j) i
  | _ + 2, A, v, i =>
      Fin.cases rfl (fun j => get_select (fun k => A k.succ) (Iter.second v) j) i

variable {d : Dialect} (layout : Indexed.MLIR.Layout d) {S : Silmaril.MLIR.Institution.Signature false}
  {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem term_expand {s : S.Ty} : (t : Silmaril.MLIR.Institution.Term S Γ s) →
    (Indexed.MLIR.term layout t).expand = Silmaril.MLIRSSA.term t
  | .var i => get_select (X := sig S) Γ (.var .z) i
  | .app (p := p) o args _ i => by
      simp only [Indexed.MLIR.term, Expr.expand, Silmaril.MLIRSSA.term]
      refine (get_select (X := sig S) p.result _ i).trans ?_
      refine congrArg (fun x => select (X := sig S) p.result (.pop (S := sig S) ⟨o⟩ x) i) ?_
      exact (tuple_gather (X := sig S) p.operand _).trans
        (congrArg _ (funext fun j => term_expand (args j)))

theorem emit_expand (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (Indexed.MLIR.emit layout b).expand = Silmaril.MLIRSSA.block b := by
  unfold Indexed.MLIR.emit Silmaril.MLIRSSA.block
  rw [Expr.expand, tuple_gather (X := sig S) Δ]
  exact congrArg _ (funext fun i => term_expand layout (b i))

end Silmaril.Proofs.SSA.IndexedKrishnaswami
