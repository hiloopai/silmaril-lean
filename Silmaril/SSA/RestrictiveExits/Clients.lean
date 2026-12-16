module

public import Silmaril.SSA.RestrictiveExits.Heap
import Silmaril.Proofs.SSA.RestrictiveExits.Cell

/-! # Freeing a cell and a checked limitation of the precondition calculation -/

public section

namespace Silmaril.SSA.RestrictiveExits.Cell

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Conservativity
open ConcurrentSyntax (BasicEq)
open scoped ProdAlg

variable {Axs : CAx (thr ℕ)} {b : Bool}

theorem live (γ : (model ℕ).env ctx) : ∃ w, w ∈ cell.sat γ :=
  Proofs.live γ

theorem disposal : Admits (specs ℕ) .unit done (dispose.emb (thr ℕ)) cell :=
  Proofs.disposal

theorem calculation : BasicEq expanded dispose :=
  Proofs.calculation

theorem no_frame (F : CAssn (thr ℕ) ctx) (hin : cell.Entails (Assn.top.star F)) :
    ¬ ∀ γ e, (Assn.top.star F).sat γ ⊆ done.at γ e :=
  Proofs.no_frame F hin

theorem dispose_typed : TypedOn (specs ℕ) (eff ℕ) Axs CRule.NoEqEffect .part done dispose cell :=
  Proofs.dispose_typed

theorem dispose_eq : CDer (specs ℕ) (eff ℕ) Axs
    (.eqReg b done (dispose.emb (thr ℕ)) (expanded.emb (thr ℕ)) cell) :=
  Proofs.dispose_eq

theorem loose_valid (f : SEOp) : (loose.sp f).Valid (loose.fresh f) :=
  Proofs.loose_valid f

theorem peek_typed : Typed loose (eff ℕ) Axs keep peek cell :=
  Proofs.peek_typed

theorem peek_not_admitted (B : sig.Ty) : ¬ Admits loose B keep (peek.emb (thr ℕ)) cell :=
  Proofs.peek_not_admitted B

theorem peek_beta : CDer loose (eff ℕ) Axs
    (.eqReg b keep ((LTm.slet .stoup peek).emb (thr ℕ)) (peek.emb (thr ℕ)) cell) :=
  Proofs.peek_beta

theorem peek_requires_inv {R : CRule → Prop} {μ : Mode}
    (h : TypedOn loose (eff ℕ) Axs R μ keep peek cell) : R .roInv :=
  Proofs.peek_requires_inv h

end Silmaril.SSA.RestrictiveExits.Cell
