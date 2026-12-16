module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

theorem proof_famE_smul (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    (π : FinPerm 𝔸) {Q : Fam} {x : Val 𝔸} {p : LPart 𝔸 (StW 𝔸 Fam) T.Fml}
    (hp : p ∈ famE T app Q x) : π • p ∈ famE T app (π • Q) (π • x) := by
  refine ⟨?_, ?_⟩
  · show π • p.1 ∈ T.sem (app (π • Q) (π • x))
    rw [happ]
    exact T.sem_smul π _ _ hp.1
  · show π • p.2 = Obs.none
    rw [hp.2]
    rfl

theorem proof_act_bind (k : sig.EOp) (a : (interp 𝔸 Fam).ty (sig.esrc k)) {X : Type}
    (d : (interp 𝔸 Fam).ty (sig.etrg k) → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).act k a)) d =
      Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) d := by
  have e : Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).act k a) =
      Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act)
        fun b => Tree.thrF (Tree.ret b) :=
    Tree.thrF_node_mk (S := gsigW 𝔸 Fam) (.inl k) a Tree.ret
  refine (congrArg (fun c => Tree.bind c d) e).trans ((Tree.bind_node _ _ d).trans ?_)
  exact congrArg (Tree.node _) (funext fun x =>
    (congrArg (fun c => Tree.bind c d) (Tree.thrF_ret x)).trans (Tree.ret_bind x d))

theorem proof_aPart_node {Γ : Ctx sig} {l : sig.LTy} {Post : Ref.PostL T l} {k : sig.EOp}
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
        ((interp 𝔸 Fam).act k ((interp 𝔸 Fam).val v γ))) d) (V, q) := by
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml)
        ((interp 𝔸 Fam).act k ((interp 𝔸 Fam).val v γ))) d) := by
    have h1 : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
        ((interp 𝔸 Fam).act k ((interp 𝔸 Fam).val v γ)) := fun π hπ => by
      rw [Ref.Interpretation.smul_act, ← Ref.Interpretation.val_smul, smul_eq_of_fixes_supp hπ]
    have h2 := Tree.supports_bind (Tree.thrF_supports (Fml := T.Fml) h1) hds
    rw [Set.union_self] at h2
    exact supports_mono (Finset.coe_subset.2 hD) h2
  show ASafeW ((erasure 𝔸 Fam).semUp T.sem) app _ _ D V _ q.1
  rw [proof_act_bind] at hsup ⊢
  exact (aSafeW_extra_iff hC).2 ⟨hsup, hV, h⟩

theorem proof_eq_acell_of_eraseP {r : APart 𝔸 Fam T.Fml} {l : 𝔸} {c : ACell Fam}
    (e : (erasure 𝔸 Fam).eraseP r = (cellE T l c).1) : r = acell T.Fml l c := by
  have e1 : eraseC r.1 = ((emp : Heap 𝔸), FMap.single l c) := congrArg Prod.fst e
  have e2 : r.2 = emp := congrArg Prod.snd e
  have h1 : r.1.1 = emp :=
    (over 𝔸).toErasure.eq_emp_of_erase (congrArg (fun w : StW 𝔸 Fam => w.1) e1)
  have h2 : r.1.2 = FMap.single l c := congrArg (fun w : StW 𝔸 Fam => w.2) e1
  exact Prod.ext (Prod.ext h1 h2) e2

end RAV.Atomic

end SSA.Designated
