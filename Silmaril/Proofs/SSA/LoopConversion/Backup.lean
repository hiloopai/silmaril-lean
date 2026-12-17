module

public import Silmaril.SSA.LoopConversion.Cuts.Defs
public import Silmaril.SSA.LoopConversion.Factor.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Branching.Thms
import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

/-! Roll feedback in both directions to reduce an effectful square to a projected one. -/

public section
namespace SSA.LoopConversion.Labels.Proofs
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' z : S.LTy}

variable {E : EqSem T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'} {Z : LTyR T.parts Γ z}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {a : CTm T Γ ξ z (.lab m)} {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ m' (.lab z)}

private theorem seq {b b' : CTm T Γ ξ k (.lab m)} {c c' : CTm T Γ ξ l (.lab k)}
    (p : CEqLab E K b b' J) (q : CEqLab E L c c' K) : CEqLab E L (b.ssubst c) (b'.ssubst c') J := by
  intro γ x w hw D hd hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  exact q.slet p γ x w hw D hd hp

private theorem assoc (b : CTm T Γ ξ k (.lab m)) (c : CTm T Γ ξ l (.lab k))
    (d : CTm T Γ ξ z (.lab l)) (γ : I.env Γ) :
    ((b.ssubst c).ssubst d).den γ = (b.ssubst (c.ssubst d)).den γ := by
  funext x
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc, CTm.den_ssubst_lab]
  congr 1
  exact funext fun y => (CTm.den_ssubst_lab c d γ y).symm

private theorem edge_seq (γ : I.env Γ) :
    ((edge (k := k) a).ssubst (edge π)).den γ = (edge (k := k) (a.ssubst π)).den γ := by
  funext w
  rw [CTm.den_ssubst_lab]
  cases w with
  | inl b => exact Tree.ret_bind _ _
  | inr x =>
    change Tree.bind ((a.ssubst (.snd .stoup)).den γ x) _ = ((a.ssubst π).ssubst (.snd .stoup)).den γ x
    rw [CTm.den_ssubst_lab, Tree.bind_assoc, assoc, CTm.den_ssubst_lab]
    congr 1
    funext y
    exact Tree.ret_bind _ _

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
include he hw

private theorem on_edge {b : CTm T Γ ξ m' (.lab m)}
    (eq : CEqLab E J' b h J) : CEqLab E (.prod K J') (edge b) (edge h) (.prod K J) := by
  have idK : CEqLab (ξ := ξ) E (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact idK.fst.pair (seq eq idK.snd)

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
  (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)

include E va vr vt in
private theorem backup_valid : CValidLab (.prod K Z) ((r.ssubst t).ssubst (edge a)) Z :=
  (seq (seq (CEqLab.refl (E := E) he hw vr) (CEqLab.refl he hw vt))
    (on_edge he hw (CEqLab.refl he hw va))).left

include vh va undo forget in
private theorem project : CEqLab E J' (a.ssubst π) h J := by
  have Aeq := CEqLab.refl (E := E) he hw va
  intro γ x w hw' D hd hp
  have p := seq Aeq forget.symm γ x w hw' D hd hp
  have q := seq undo (CEqLab.refl he hw vh) γ x w hw' D hd hp
  rw [assoc, CTm.den_ssubst_lab .stoup h] at q
  change RelAt E J' γ D _ (Tree.bind (Tree.ret x) (h.den γ)) w at q
  rw [Tree.ret_bind] at q
  exact p.trans q

include vt vu vh va vr undo forget in
theorem backup_square (sq : UniformDer.Square E K J J' t u h) :
    UniformDer.Square E K Z J' ((r.ssubst t).ssubst (edge a)) u π := by
  have Req := CEqLab.refl (E := E) he hw vr
  have Teq := CEqLab.refl (E := E) he hw vt
  have Ueq := CEqLab.refl (E := E) he hw vu
  have H := project he hw vh va undo forget
  let b := (r.ssubst t).ssubst (edge a)
  change CEqLab E (.prod K J') (b.ssubst (edge π)) (π.ssubst u) Z
  intro γ x w hw' D hd hp
  have p := seq (seq Req Teq) (on_edge he hw H) γ x w hw' D hd hp
  have q := seq Req sq γ x w hw' D hd hp
  have s := seq forget Ueq γ x w hw' D hd hp
  rw [assoc] at s
  rw [assoc r t (edge h)] at p
  unfold b
  rw [assoc, CTm.den_ssubst_lab, edge_seq]
  rw [CTm.den_ssubst_lab] at p
  exact (p.trans q).trans s

-- Roll the initial restore around the loop. The save followed by restore
-- now cancels on each backedge at the original invariant.
include ve vt vr va undo in
private theorem restore_loop :
    CEqLab E L (.fix e ((r.ssubst t).ssubst (edge a))) (r.ssubst (.fix e t)) Z := by
  have vb := backup_valid (E := E) he hw vt va vr
  refine factored he hw ve vr (b := t.ssubst (edge a)) (CEqLab.of_eq he hw vb (assoc r t (edge a))) ?_
  have p := seq (CEqLab.refl he hw vt) (on_edge he hw undo)
  intro γ x w hw' D hd hp
  have q := p γ x w hw' D hd hp
  have id : (edge (k := k) (.stoup : CTm T Γ ξ m (.lab m))).den γ = Tree.ret := by
    funext y
    cases y <;> rfl
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, id, Tree.bind_ret] at q
  rw [assoc, CTm.den_ssubst_lab, edge_seq]
  exact q

include ve vt vu vh va vr undo forget in
theorem backup_iff :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J ↔
      CEqLab E L (.fix e ((r.ssubst t).ssubst (edge a))) (π.ssubst (.fix e u)) Z := by
  have Ueq := (CEqLab.refl (E := E) he hw ve).fix (CEqLab.refl he hw vu)
  constructor
  · intro old
    have lhs := (restore_loop he hw ve vt va vr undo).trans (seq (CEqLab.refl he hw vr) old)
    have rhs := seq forget Ueq
    intro γ x w hw' D hd hp
    have q := rhs γ x w hw' D hd hp
    rw [assoc] at q
    exact (lhs γ x w hw' D hd hp).trans q
  · intro new
    have lhs := (wrap he hw ve vt va vr undo).trans (seq (CEqLab.refl he hw va) new)
    have rhs := seq (project he hw vh va undo forget) Ueq
    intro γ x w hw' D hd hp
    have q := rhs γ x w hw' D hd hp
    rw [assoc] at q
    exact (lhs γ x w hw' D hd hp).trans q

theorem with_backup (unif : E.UnifN)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
    (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)
    (pure : π.Pure) (names : π.KeepsNames Z)
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J := by
  apply (backup_iff he hw ve vt vu vh va vr undo forget).mpr
  exact CEqLab.fixUnifN he hw unif pure names ve (backup_valid (E := E) he hw vt va vr) vu forget.right
    (backup_square he hw vt vu vh va vr undo forget sq)

variable (hi : I.mach.NoInvent) (hl : ∀ b, I.mach.LocalAct b)
  (trip : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J (a.ssubst r) .stoup J)
  (proj : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) J' (r.ssubst h) π Z)
  (pure : π.Pure) (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)

include hi hl va in
private theorem prefix_order {v w : CTm T Γ ξ l (.lab z)} (h : Ordered Z v w) :
    Ordered J (a.ssubst v) (a.ssubst w) := by
  intro γ x q hq D hx hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  have hv := (va γ x q hq D hx hp).names he hw (Finset.subset_union_left.trans hx) hp
  refine Pool.LeR.bind_right hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (Q := Machine.namesPost (postD Z γ q.2))
    (fun _ _ h _ he => ⟨he.1, he.2.trans h⟩) (fun _ _ _ => subset_rfl)
    (v.funSupports_den γ) (w.funSupports_den γ) (Finset.subset_union_left.trans hx) hv ?_
  rintro U y p sub hy ⟨⟨O, hin⟩, hp⟩
  exact h γ y (p, q.2.set O) hin U
    (Finset.union_subset ((Finset.subset_union_left.trans hx).trans sub) (SSA.Ref.supp_of_supports_ret hy)) hp

include ve vt vu vh va vr hi hl trip proj pure sq

theorem backup_forward : Ordered J (h.ssubst (.fix e u)) (.fix e t) := by
  let R := PoolOrders.SC.EqSem.pool T he hi hw hl
  have vb := backup_valid (E := R) he hw vt va vr
  have psq := backup_square he hw vt vu vh va vr trip proj sq
  have hrev := RunUniformity.feedback_stuck he hi hw hl pure ve vb vu proj.right psq
  have cmp := prefix_order he hw va hi hl (fun γ x w hs D hx hp => (hrev γ x w hs D hx hp).2)
  have source := wrap he hw ve vt va vr trip
  have target := seq (project he hw vh va trip proj)
    ((CEqLab.refl (E := R) he hw ve).fix (CEqLab.refl he hw vu))
  intro γ x w hs D hx hp
  have d := (target γ x w hs D hx hp).2.2.2
  rw [assoc] at d
  exact (d.trans (cmp γ x w hs D hx hp)).trans (source γ x w hs D hx hp).2.2.2

theorem backup_iff_no_isolation :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ¬ UniformSwap.IsolatedInput Z (.fix e ((r.ssubst t).ssubst (edge a))) π := by
  have vb := backup_valid (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw vt va vr
  have psq := backup_square he hw vt vu vh va vr trip proj sq
  exact (backup_iff he hw ve vt vu vh va vr trip proj).trans
    ((RunUniformity.feedback_iff_pool he hi hw hl pure ve vb vu proj.right psq).trans
      (UniformSwap.feedback_iff_no_isolation he hi hw hl pure ve vb vu proj.right
        (RunUniformity.forget_square he hi hw hl psq)))

theorem backup_iff_no_marked (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ∀ γ x q y b, q ∈ Z.at γ x → π.den γ x = Tree.ret y →
        b ∈ supp x → b ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates I.Mt T.sem
          ((CTm.fix e ((r.ssubst t).ssubst (edge a))).den γ) (supp γ) x q.1 b := by
  have vb := backup_valid (E := PoolOrders.SC.EqSem.pool T he hi hw hl) he hw vt va vr
  have psq := backup_square he hw vt vu vh va vr trip proj sq
  exact (backup_iff he hw ve vt vu vh va vr trip proj).trans
    ((RunUniformity.feedback_iff_pool he hi hw hl pure ve vb vu proj.right psq).trans
      (UniformSwap.feedback_iff_no_marked he hi hw hl pure ve vb vu proj.right
        (RunUniformity.forget_square he hi hw hl psq) hf))

end SSA.LoopConversion.Labels.Proofs
