module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

theorem famE_smul (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    (π : FinPerm 𝔸) {Q : Fam} {x : Val 𝔸} {p : LPart 𝔸 (StW 𝔸 Fam) T.Fml}
    (hp : p ∈ famE T app Q x) : π • p ∈ famE T app (π • Q) (π • x) :=
  proof_famE_smul happ π hp

/-! ## The node of an operation -/

/-- The tree of an action, then `d`, is the node of the action with `d` after it. -/
theorem act_bind (k : sig.EOp) (a : (interp 𝔸 Fam).ty (sig.esrc k)) {X : Type}
    (d : (interp 𝔸 Fam).ty (sig.etrg k) → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).act k a)) d =
      Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) d :=
  proof_act_bind k a d

/-- **The node of an operation with a clause, in the relation of the stage.**  It is safe if the
clause on the machine holds of the safety of what follows. -/
theorem aPart_node {Γ : Ctx sig} {l : sig.LTy} {Post : Ref.PostL T l} {k : sig.EOp}
    {C : XCl 𝔸 (_root_.SSA.RAV.Atomic.asig 𝔸) (CMem 𝔸 Fam) T.Fml k}
    (hC : Protocols.atFam ((erasure 𝔸 Fam).semUp T.sem) app k = some C)
    (v : Tm sig .pure Γ (sig.esrc k)) {γ : (interp 𝔸 Fam).env Γ}
    {d : (interp 𝔸 Fam).ty (sig.etrg k) → T.Tr ((interp 𝔸 Fam).lab l)}
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) {q : LPart 𝔸 (CMem 𝔸 Fam) T.Fml}
    (h : C.holds ((interp 𝔸 Fam).val v γ) D V q.1 fun D' V' b p' =>
      (aPart T app).safe Post D' (d b) (V', (p', q.2))) :
    (aPart T app).safe Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml)
        ((interp 𝔸 Fam).act k ((interp 𝔸 Fam).val v γ))) d) (V, q) :=
  proof_aPart_node hC v hds hD hV h

/-- A part whose erasure is one cell is that cell. -/
theorem eq_acell_of_eraseP {r : APart 𝔸 Fam T.Fml} {l : 𝔸} {c : ACell Fam}
    (e : (erasure 𝔸 Fam).eraseP r = (cellE T l c).1) : r = acell T.Fml l c :=
  proof_eq_acell_of_eraseP e

/-- The erasure of the part with one cell. -/
theorem eraseP_acell (l : 𝔸) (c : ACell Fam) :
    (erasure 𝔸 Fam).eraseP (acell T.Fml l c) = (cellE T l c).1 :=
  Prod.ext (Prod.ext (over 𝔸).toErasure.erase_emp rfl) rfl

/-- A view that is current for a cell has seen its start. -/
theorem t0_le_of_curC {V : RA.View 𝔸} {l : 𝔸} {c : ACell Fam}
    (h : CurC V (acell T.Fml l c).1) : c.t0 ≤ V.ts l :=
  h.2 l c (FMap.val_single_self l c)

/-! ## `xchg` -/

variable (T app) in
/-- **The specification of `xchg(l, w')`**: the token `at_q(l, Q)` is kept; the step takes
`Q(x)` for the value `x` it returns, and puts `Q(w')`. -/
noncomputable def xchgSpec
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    Ref.OpSpec T (.inr Op.xchg : sig.EOp) where
  G := .unit
  Ann := TokAnn Fam
  side _ := True
  pre a v _ := atE T a.q v.1 a.fam
  post a v _ _ := atE T a.q v.1 a.fam
  take a _ _ x := famE T app a.fam x
  put a v _ _ := famE T app a.fam v.2
  side_smul _ _ _ := trivial
  pre_smul π _ _ _ _ hp := atE_smul π hp
  post_smul π _ _ _ _ _ hp := atE_smul π hp
  take_smul π _ _ _ _ _ hp := famE_smul happ π hp
  put_smul π _ _ _ _ _ hp := famE_smul happ π hp

end RAV.Atomic

end SSA.Designated
