module

public import Silmaril.Proofs.SSA.ThreadLaws.Finish
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms

/-! Local syntax in Neel Krishnaswami's SSA gives local model actions, including typed ghosts. -/

public section

namespace SSA.Ref.ThreadLaws

open Nom SepAlg Pool.ThreadLaws
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

private theorem local_only {a : I.sig.Act}
    (h : Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W a → I.M.LocalAct a) :
    I.Mt.LocalAct a := by
  by_cases he : Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W a
  · exact Machine.only_localAct_of he (h he)
  · have no : ∀ w, I.Mt.step a w = none := Machine.only_step_not he
    exact ⟨fun h0 => (h0 (no _)).elim, fun h0 => (h0 (no _)).elim, fun h0 => (h0 (no _)).elim⟩

private theorem local_op (a : I.sig.Act) (hl : I.Mt.LocalAct a) :
    Machine.Acts (localNode I.Mt) (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op (R := I.sig.R) a)) := by
  rw [Tree.op, Tree.thrF_node]
  refine Machine.Acts.node_intro hl (fun b => ?_)
  erw [Tree.thrF_ret]
  exact Machine.Acts.ret _ _

@[reducible] private def LocalDen (T : ThrModel I) (l : S.LTy) : (m : S.CTy) → CSem T l m → Prop
  | .lab _, f => ∀ x, Machine.Acts (localNode I.Mt) (f x)
  | .reg, c => Machine.Acts (localNode I.Mt) c

private theorem local_den (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    {Γ : Ctx S} → {l : S.LTy} → {m : S.CTy} → (d : CTm T Γ l m) → d.Local →
    (γ : I.env Γ) → LocalDen T l m (d.den γ)
  | _, _, _, .stoup, _, _ => fun x => Machine.Acts.ret _ x
  | _, _, _, .fst d, h, γ => fun x => local_den hW hL d h γ (.inl x)
  | _, _, _, .snd d, h, γ => fun x => local_den hW hL d h γ (.inr x)
  | _, _, _, .pair d e, h, γ => fun x => match x with
    | .inl x => local_den hW hL d h.1 γ x
    | .inr x => local_den hW hL e h.2 γ x
  | _, _, _, .top, _, _ => fun x => x.elim
  | _, _, _, .lam r, h, γ => fun x => local_den hW hL r h (γ, x)
  | _, _, _, .fix d e, h, γ => fun x =>
    (Machine.Acts.dagger (local_den hW hL e h.2 γ) x).bind (local_den hW hL d h.1 γ)
  | _, _, _, .app d v, h, γ => local_den hW hL d h γ (I.val v γ)
  | _, _, _, .let_ v d, h, γ => local_den hW hL d h (γ, I.val v γ)
  | _, _, _, .letpair v d, h, γ => local_den hW hL d h ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v d e, h, γ => by
    simp only [CTm.den]
    cases I.val v γ with
    | inl x => exact local_den hW hL d h.1 (γ, x)
    | inr x => exact local_den hW hL e h.2 (γ, x)
  | _, _, _, .abort v, _, γ => (I.val v γ).elim
  | _, _, .lab _, .slet d e, h, γ => fun x =>
    (local_den hW hL e h.2 γ x).bind (local_den hW hL d h.1 γ)
  | _, _, .reg, .slet d e, h, γ =>
    Machine.Acts.bind (local_den hW hL e h.2 γ) (local_den hW hL d h.1 γ)
  | _, _, _, .op f v d, h, γ => by
    refine Machine.Acts.bind ?_ (fun x => local_den hW hL d h (γ, x))
    exact local_op _ (local_only (fun _ => Machine.localAct_base (hL ⟨f, I.val v γ⟩)))
  | _, _, _, .exhale A P d, h, γ => by
    refine Machine.Acts.bind ?_ (fun x => local_den hW hL d h (γ, x))
    exact local_op _ (local_only (fun he => Machine.localAct_exhale hW he))
  | _, _, _, .observe A P d, h, γ => by
    refine Machine.Acts.bind ?_ (fun x => local_den hW hL d h (γ, x))
    exact local_op _ (local_only (fun he => Machine.localAct_observe hW he))
  | _, _, _, .new d, h, γ => by
    refine Machine.Acts.bind ?_ (fun x => local_den hW hL d h (γ, I.ofName x))
    exact local_op _ (local_only (fun _ => Machine.localAct_new hW))
  | _, _, _, .inhale .., h, _ => h.elim
  | _, _, _, .fork .., h, _ => h.elim
  | _, _, _, .join .., h, _ => h.elim
  | _, _, _, .detach .., h, _ => h.elim
  | _, _, _, .newlock .., h, _ => h.elim
  | _, _, _, .acquire .., h, _ => h.elim
  | _, _, _, .release .., h, _ => h.elim
  | _, _, _, .destroy .., h, _ => h.elim

theorem acts_local (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {Γ : Ctx S} {l : S.LTy} {c : CTm T Γ l .reg} (hc : c.Local) (γ : I.env Γ) :
    Machine.Acts (localNode I.Mt) (c.den γ) := local_den hW hL c hc γ

end SSA.Ref.ThreadLaws
