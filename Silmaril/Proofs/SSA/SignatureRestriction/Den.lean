module

public import Silmaril.SSA.SignatureRestriction.Den.Defs

/-! X0 for all annotated constructors of Neel Krishnaswami’s calculus. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base

section Trees

variable {S U : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)] {f : ActSig.Hom 𝔸 S U}
  (hb : f.RetBij) {X Y Z V : NomCat.{0,0} 𝔸} (e : X = Y) (d : Z = V) {F : Type}

local notation "Src" => Tree (ActSig.R (thrSigF 𝔸 F S))
local notation "Tgt" => Tree (ActSig.R (thrSigF 𝔸 F U))

omit [Infinite 𝔸] in
private theorem return_eq (x : X) :
    tree hb e (Tree.ret x : Src X) = Tree.ret (elem e x) := by
  cases e; exact Tree.relabel_ret _ _ _

omit [Infinite 𝔸] in
private theorem bind_eq {a : Src X} {b : Tgt Y} {k : X → Src Z} {l : Y → Tgt V}
    (ha : tree hb e a = b) (hk : ∀ x, tree hb d (k x) = l (elem e x)) :
    tree hb d (Tree.bind a k) = Tree.bind b l := by
  cases e; cases d
  exact (Tree.relabel_bind f hb a k).trans (congrArg₂ Tree.bind ha (funext hk))

omit [Infinite 𝔸] in
private theorem dagger_eq {a : X → Src (Z ⊕ X)} {b : Y → Tgt (V ⊕ Y)}
    (ha : ∀ x, tree hb (congrArg₂ sumObj d e) (a x) = b (elem e x)) (x : X) :
    tree hb d (Tree.dagger a x) = Tree.dagger b (elem e x) := by
  cases e; cases d
  exact (Tree.relabel_dagger f hb a x).trans (congrArg (fun c => Tree.dagger c x) (funext ha))

omit [Infinite 𝔸] in
private theorem thr_eq (k : ThrKind) {v w : ThrKind.ArgF 𝔸 F k}
    {a : ThrKind.Ret 𝔸 k → Src X} {b : ThrKind.Ret 𝔸 k → Tgt Y}
    (hv : v = w) (ha : ∀ x, tree hb e (a x) = b x) :
    tree hb e (Tree.bind (Tree.thrOp k v) a) = Tree.bind (Tree.thrOp k w) b := by
  cases e; subst w
  rw [Tree.thrOp_bind, Tree.thrOp_bind]
  exact (Tree.relabel_thr f hb k v a).trans (congrArg _ (funext ha))

omit [Infinite 𝔸] in
private theorem stop_eq : tree hb e (Tree.stopT : Src X) = Tree.stopT :=
  thr_eq hb e .stop rfl (fun x => x.elim)

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem op_node {A : Type} (k : S.Kind) (v : S.Arg k) (a : S.Ret k → Src A) :
    Tree.bind (Tree.thrF (Tree.op (R := S.R) ⟨k, v⟩)) a =
      Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) a := by
  unfold Tree.op
  erw [Tree.thrF_node_mk, Tree.bind_node]
  exact congrArg _ (funext fun x => by erw [Tree.thrF_ret, Tree.ret_bind])

omit [Infinite 𝔸] in
private theorem op_eq (k : S.Kind) {v : S.Arg k} {w : U.Arg (f.kind k)}
    {a : S.Ret k → Src X} {b : U.Ret (f.kind k) → Tgt Y}
    (hv : f.arg k v = w) (ha : ∀ x, tree hb e (a (f.ret k x)) = b x) :
    tree hb e (Tree.bind (Tree.thrF (Tree.op (R := S.R) ⟨k, v⟩)) a) =
      Tree.bind (Tree.thrF (Tree.op (R := U.R) ⟨f.kind k, w⟩)) b := by
  cases e; subst w
  rw [op_node, op_node]
  exact (Tree.relabel_act f hb k v a).trans (congrArg _ (funext ha))

end Trees

private theorem den_call {Δ : Ctx t} {η : Comp Δ} {l : t.LTy} (k : t.EOp) {A Z : t.Ty}
    (e : t.esrc k = A) (d : t.etrg k = Z) (v : Tm t .pure η.ctx A)
    (r : CTm T (Z :: Δ) η.c l .reg) (γ : I.env Δ) :
    (CTm.op k (Tm.castTy e.symm v) (SignatureTransport.castBody d.symm r)).den γ =
      Tree.bind (Tree.thrF (I.act k (cast (congrArg I.ty e.symm) (I.val v.lg γ))))
        (fun b => r.den (γ, cast (congrArg I.ty d) b)) := by
  subst A; subst Z
  simp only [CTm.den, cast_eq, SignatureTransport.castBody, Tm.castTy]

private theorem formula_at (F : FmlIn T₀ Γ) (γ : (I₀).env Γ) :
    ((annotations h I hf hl T).formula F).at (elem (env Γ) γ) = F.at γ :=
  congrArg F.at (env_inverse h I hf hl γ)

private theorem extend {A : s.Ty} (γ : (I₀).env Γ) (a : (I₀).ty A) :
    elem (env (A :: Γ)) (γ, a) = (elem (env Γ) γ, elem (ty A) a) :=
  elem_pair (env Γ) (ty A) γ a

/-- X0 on the entire annotated syntax, including recursive labels. -/
theorem den (r : CTm T₀ Γ ξ L P) (γ : (I₀).env Γ) :
    DenEq h I hf hl T L P (r.den γ) ((term h I hf hl T r).den (elem (env Γ) γ)) := by
  induction r with
  | @stoup Γ ξ L =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    exact fun x => return_eq (actionReplies h I hf hl) (exitEq L) x
  | @fst Γ ξ L A B r ih =>
    intro x
    have H := ih γ (.inl x)
    erw [elem_inl (exitEq A) (exitEq B)] at H
    exact H
  | @snd Γ ξ L A B r ih =>
    intro x
    have H := ih γ (.inr x)
    erw [elem_inr (exitEq A) (exitEq B)] at H
    exact H
  | @pair Γ ξ L A B r u ih ih' =>
    intro x; cases x with
    | inl x => erw [elem_inl (exitEq A) (exitEq B)]; exact ih γ x
    | inr x => erw [elem_inr (exitEq A) (exitEq B)]; exact ih' γ x
  | top => exact fun x => x.elim
  | lam r ih =>
    intro x
    have H := ih (γ, x)
    erw [extend h I hf hl] at H
    exact H
  | @fix Γ ξ L A B r u ih ih' =>
    intro x
    exact bind_eq _ (exitEq A) (exitEq L) (dagger_eq _ (exitEq B) (exitEq A) (ih' γ) x) (ih γ)
  | app r v ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [value_den h I hf hl T]
    exact ih γ _
  | let_ v r ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [value_den h I hf hl T, ← extend h I hf hl]
    exact ih _
  | @op Γ ξ L k v r ih =>
    simp only [term, SignatureTransport.Annotations.term]
    erw [den_call h I T (h.eop k) (h.esrc k) (h.etrg k), CTm.den, value_den h I hf hl T, tyElem]
    apply op_eq (actionReplies h I hf hl) (exitEq L) (.inl k) rfl
    intro x
    have H := ih (γ, (h.actHom (𝔸 := 𝔸) I.base).ret k x)
    erw [extend h I hf hl, tyElem] at H
    simp only [Sig.Hom.actHom, TyDen.toMap_ofMap] at H
    exact H
  | @letpair Γ ξ L A B v r ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [value_den h I hf hl T, elem_pair (ty A) (ty B)]
    have H := ih ((γ, ((I₀).val v.lg γ).1), ((I₀).val v.lg γ).2)
    erw [extend h I hf hl (Γ := A :: Γ) (A := B), extend h I hf hl (Γ := Γ) (A := A)] at H
    exact H
  | @case Γ ξ L A B v r u ih ih' =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [value_den h I hf hl T]
    cases (I₀).val v.lg γ with
    | inl a =>
      erw [elem_inl (ty A) (ty B)]
      have H := ih (γ, a)
      erw [extend h I hf hl] at H
      exact H
    | inr b =>
      erw [elem_inr (ty A) (ty B)]
      have H := ih' (γ, b)
      erw [extend h I hf hl] at H
      exact H
  | abort v => exact ((I₀).val v.lg γ).elim
  | @slet Γ ξ L M P r u ih ih' =>
    cases P with
    | lab _ => exact fun x => bind_eq _ (exitEq M) (exitEq L) (ih' γ x) (ih γ)
    | reg => exact bind_eq _ (exitEq M) (exitEq L) (ih' γ) (ih γ)
  | @observe Γ ξ L A P r ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [family_den h I hf hl T]
    apply op_eq (actionReplies h I hf hl) (exitEq L) (.inr (.observe A)) rfl
    intro x
    have H := ih (γ, elem (ty A).symm x)
    erw [extend h I hf hl, elem_inv (ty A).symm] at H
    exact H
  | @fork Γ ξ L P Q c r ih ih' =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [formula_at, formula_at]
    apply thr_eq (actionReplies h I hf hl) (exitEq L) .fork rfl
    rintro (a | x)
    · have H := ih' (γ, T.tidN.of a)
      erw [extend h I hf hl (Γ := Γ) (A := .base N.tid)] at H
      exact H
    · exact bind_eq _ (exitEq (.arr .unit)) (exitEq L) (ih γ) (fun _ => stop_eq _ _)
  | @newlock Γ ξ L R r ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [formula_at]
    apply thr_eq (actionReplies h I hf hl) (exitEq L) .newlock rfl
    intro a
    have H := ih (γ, T.lckN.of a)
    erw [extend h I hf hl (Γ := Γ) (A := .base N.lck)] at H
    exact H
  | join v r ih | detach v r ih | acquire v r ih | release v r ih | destroy v r ih =>
    simp only [term, SignatureTransport.Annotations.term, CTm.den]
    erw [value_den h I hf hl T]
    exact thr_eq _ _ _ rfl (fun _ => ih γ)

end SSA.SignatureRestriction.Proofs
