module

public import Silmaril.SSA.LoopConversion.Factor.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

/-! Wrap the old loop in a change of representation, then forget the backup. -/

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

theorem with_backup (unif : E.UnifN)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
    (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)
    (pure : π.Pure) (names : π.KeepsNames Z)
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J := by
  have Aeq := CEqLab.refl (E := E) he hw va
  have Req := CEqLab.refl (E := E) he hw vr
  have Teq := CEqLab.refl (E := E) he hw vt
  have Ueq := CEqLab.refl (E := E) he hw vu
  have H : CEqLab E J' (a.ssubst π) h J := by
    intro γ x w hw' D hd hp
    have p := seq Aeq forget.symm γ x w hw' D hd hp
    have q := seq undo (CEqLab.refl he hw vh) γ x w hw' D hd hp
    rw [assoc, CTm.den_ssubst_lab .stoup h] at q
    change RelAt E J' γ D _ (Tree.bind (Tree.ret x) (h.den γ)) w at q
    rw [Tree.ret_bind] at q
    exact p.trans q
  let b := (r.ssubst t).ssubst (edge a)
  have vb : CValidLab (.prod K Z) b Z := (seq (seq Req Teq) (on_edge he hw Aeq)).left
  have psq : UniformDer.Square E K Z J' b u π := by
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
  have new := CEqLab.fixUnifN he hw unif pure names ve vb vu forget.right psq
  have lhs := (wrap he hw ve vt va vr undo).trans (seq Aeq new)
  have rhs := seq H ((CEqLab.refl he hw ve).fix Ueq)
  intro γ x w hw' D hd hp
  have q := rhs γ x w hw' D hd hp
  rw [assoc] at q
  exact (lhs γ x w hw' D hd hp).trans q

end SSA.LoopConversion.Labels.Proofs
