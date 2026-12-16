module

public import Silmaril.SSA.ThreadCounterexamples.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.Proofs.SSA.ThreadCounterexamples.Shared
import Silmaril.Proofs.SSA.ThreadCounterexamples.Typing
import Silmaril.Proofs.SSA.ThreadCounterexamples.Observed

/-!
# Refuting the two open equations

Apply Neel Krishnaswami's P6 at the empty state and frame. The closing
contexts use no equality-based effect transfer. OuterSoundness supplies
T2 for the entire standard equation calculus at either flag.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom Ref SSA.Std SepAlg ClosedPoolSafety DeadlockOutcomes
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {P : CAssn (thr 𝔸) Γ} {r s : CTm (thr 𝔸) Γ k .reg} {A : sig.Ty}

private theorem refute {C : CCtx (thr 𝔸) Γ k [] (.arr A) .reg}
    (hc : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect L P
      (.reg (returns 𝔸 A) C (root 𝔸 [])))
    (hr : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.reg .part L r P Fx.none))
    (hs : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.reg .part L s P Fx.none))
    (hn : (model 𝔸).Mt.withSched.out (run (closedPool (C.plug r))) emp ≠
      (model 𝔸).Mt.withSched.out (run (closedPool (C.plug s))) emp) :
    ¬ PoolEqAt r s P := by
  intro e
  apply hn
  exact (CCtxDer.out_eq_of_poolEqAt equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun h => h.1 rfl) (fun h => h.2 rfl) (OuterSoundness.standard hr.toCDer).1
    (OuterSoundness.standard hs.toCDer).1 e hc PUnit.unit (o := Obs.obs ⊤ ∅)
    ⟨rfl, rfl⟩ (join_emp emp)).1

public theorem borrower_not_poolEqAt :
    ¬ PoolEqAt (borrower true) (borrower false) (borrowerPre 𝔸) :=
  refute sharedCtx_der (borrower_der true .part) (borrower_der false .part)
    (shared_ne (Model.mt_equivariant equivariant) (Model.mt_noInvent noInvent Heap.w1) emp)

public theorem relay_not_poolEqAt :
    ¬ PoolEqAt (relay true) (relay false) (relayPre 𝔸) :=
  refute idsCtx_der (relay_der true .part) (relay_der false .part)
    (ids_ne (Model.mt_equivariant equivariant) (Model.mt_noInvent noInvent Heap.w1) emp)

public theorem borrower_not_derivable (flag : Bool) (K : LTyR (thr 𝔸).parts [.base .lck] (.arr .unit)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg flag K (borrower true) (borrower false) (borrowerPre 𝔸)) :=
  fun h => borrower_not_poolEqAt (OuterSoundness.region h).2.2

public theorem relay_not_derivable (flag : Bool) (K : LTyR (thr 𝔸).parts [.base .tid] (.arr idsTy)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg flag K (relay true) (relay false) (relayPre 𝔸)) :=
  fun h => relay_not_poolEqAt (OuterSoundness.region h).2.2

public theorem shared_not_total (ε : Fx) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (returns 𝔸 .unit) (shared true) (root 𝔸 []) ε) := by
  intro h
  have he := Model.mt_equivariant (I := model 𝔸) equivariant
  have hi := Model.mt_noInvent (I := model 𝔸) noInvent Heap.w1
  have ht := CValidRegT.run_tripleTotal equivariant Heap.w1 (OuterSoundness.standard h).1
    (Pre := {emp}) (by rintro _ rfl; exact ⟨rfl, rfl⟩)
  have hm := (pool_total_iff he hi).mp ht emp rfl emp emp (join_emp emp)
  have hd : .deadlock ∈ pool (model 𝔸).Mt (closedPool (shared true)) emp := by
    rw [shared_pool he hi]
    rfl
  obtain ⟨_, _, _, _, eq, _⟩ := hm.2 hd
  cases eq

end SSA.ThreadCounterexamples.Proofs
