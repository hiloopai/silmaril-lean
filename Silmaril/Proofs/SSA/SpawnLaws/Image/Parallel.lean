module

public import Silmaril.SSA.SpawnLaws.Image.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Image.Actions
import Silmaril.Proofs.SSA.SpawnLaws.Image.Rename

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg

variable {A B : S.Ty} (γ : I.env Γ)

private theorem cont_sup (k : RTm I (B :: A :: Γ) l .reg) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun p : I.ty A × I.ty B => k.den ((γ, p.1), p.2)) := by
  intro π hπ p
  change π • k.den ((γ, p.1), p.2) = _
  have h : π • k.den ((γ, p.1), p.2) = k.den ((π • γ, π • p.1), π • p.2) :=
    RTm.den_smul π k _
  rw [h, smul_eq_of_fixes_supp hπ]
  rfl

private theorem pair_sup (b : RTm I Γ (.arr B) .reg) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      (fun x : I.ty A => (b.den γ).bind fun y => Tree.ret (x, y)) := by
  intro π hπ x
  change π • ((b.den γ).bind fun y => Tree.ret (x, y)) = _
  rw [Tree.smul_bind, b.supports_den γ π hπ]
  congr 1
  funext y
  rw [Tree.smul_ret, Prod.smul_mk, smul_inv_smul]

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)
  {a a' : RTm I Γ (.arr A) .reg} {b b' : RTm I Γ (.arr B) .reg}
  {k k' : RTm I (B :: A :: Γ) l .reg}
  {P₁ P₂ F : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
  {φ₁ φ₂ : Fx}

include hE hI hW in
private theorem agree_pair
    (ta : TypReg (.arr A Q₁ φ₁) a P₁) (tb : TypReg (.arr B Q₂ φ₂) b P₂)
    (ha : AgreeReg a a' P₁) (hb : AgreeReg b b' P₂) :
    I.M.Agree ((a.den γ).bind fun x => (b.den γ).bind fun y => Tree.ret (x, y))
      ((a'.den γ).bind fun x => (b'.den γ).bind fun y => Tree.ret (x, y))
      (star (P₁.sat γ) (P₂.sat γ)) := by
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have n := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have hq := (LTyR.arr A Q₁ φ₁).supports_post γ
  have hqf := supports_starPost hq (P₂.supports γ)
  rw [Set.union_self] at hqf
  refine Machine.Agree.bind e n (a.supports_den γ) (a'.supports_den γ)
    (pair_sup γ b) (pair_sup γ b') hqf (Machine.Triple.frame hq (P₂.supports γ) (ta γ))
    ((ha γ).frame _) fun x => ?_
  have hx : FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      (fun y : I.ty B => (Tree.ret (x, y) : I.T _)) := by
    intro π hπ y
    change π • Tree.ret (x, y) = _
    rw [Tree.smul_ret, Prod.smul_mk, smul_eq_of_fixes_supp hπ]
  have hy := Machine.Agree.bind e n (b.supports_den γ) (b'.supports_den γ)
    hx hx ((LTyR.arr B Q₂ φ₂).supports_post γ) (tb γ) (hb γ) (fun _ => Machine.Agree.refl _ _)
  rintro v ⟨v₁, v₂, -, hv, j⟩ g w j'
  obtain ⟨f, -, jf⟩ := join_assoc (join_comm j) j'
  exact hy v₂ hv f w jf

include hE hI hW progress in
theorem agree_ordered {m₁ m₂ : Mode} {ε₁ ε₂ : Fx}
    (va : ValidReg m₁ (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m₂ (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (ta : a.Thr) (tb : b.Thr)
    (ha : AgreeReg a a' P₁) (hb : AgreeReg b b' P₂)
    (hk : AgreeReg k k' ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    AgreeReg (.par a b k) (ordered a' b' k') ((P₁.star P₂).star F) := by
  intro γ
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have n := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  have thread := Machine.Thread.inter I.sch e hW (I.tAct_persAct hW) (Or.inr rfl)
    (va.thread ta γ) (vb.thread tb γ)
  obtain ⟨_, hs⟩ := thread.sup
  obtain ⟨s, hq⟩ := thread.supQ
  have hqf := supports_starPost hq (F.supports γ)
  rw [← Finset.coe_union] at hqf
  have hp := I.sch.agree_inter_seq_left_ghost hE hI hW progress
    (local_of_noInhale na ta γ) (tb γ) (va.typ γ) (vb.typ γ) (a.supports_den γ) (b.supports_den γ)
  have hp' := agree_pair γ hE hI hW va.typ vb.typ ha hb
  have hs' := Tree.supports_bind (a'.supports_den γ) (pair_sup (A := A) γ b')
  rw [Set.union_self] at hs'
  have h := Machine.Agree.bind e n hs hs' (cont_sup γ k) (cont_sup γ k') hqf
    (Machine.Triple.frame hq (F.supports γ) thread.triple) ((hp.trans hp').frame _)
    (fun p => (hk ((γ, p.1), p.2)).mono (par_post_sub γ p))
  rw [den_ordered]
  simp only [Tree.bind_assoc, Tree.ret_bind] at h
  exact h

include hE hI hW progress in
theorem par_total {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg .tot (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg .tot (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr)
    (vk : ValidReg .tot L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg .tot L (.par a b k) ((P₁.star P₂).star F) Fx.none := by
  intro γ
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have ht := Machine.Thread.inter I.sch e hW (I.tAct_persAct hW) (Or.inr rfl)
    (va.thread ta γ) (vb.thread tb γ)
  obtain ⟨_, hs⟩ := ht.sup
  obtain ⟨_, hq⟩ := ht.supQ
  have pair := I.sch.inter_tripleTotal_ghost hE hI hW progress
    (local_of_noInhale na ta γ) (local_of_noInhale nb tb γ) (va γ).1 (vb γ).1
    ((LTyR.arr A Q₁ φ₁).supports_post γ) ((LTyR.arr B Q₂ φ₂).supports_post γ)
    (a.supports_den γ) (b.supports_den γ)
  have hqf := supports_starPost hq (F.supports γ)
  rw [← Finset.coe_union] at hqf
  refine Machine.holdsL_none_iff.mpr (Machine.TripleTotal.bind e hs hqf (L.supports_post γ)
    (Machine.TripleTotal.frame hq (F.supports γ) pair) fun p => ?_)
  have hh := (vk ((γ, p.1), p.2)).1
  rw [LTyR.post_wk, LTyR.post_wk] at hh
  exact ⟨fun v h => hh.1 v (par_post_sub γ p h), fun v h => hh.2 v (par_post_sub γ p h)⟩

include hE hI hW in
theorem ordered_valid {m : Mode} {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg m (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m (.arr B Q₂ φ₂) b P₂ ε₂)
    (vk : ValidReg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg m L (ordered a b k) ((P₁.star P₂).star F) (ε₁.both (ε₂.both ε)) := by
  intro γ
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have n := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
  let K : RTm I (A :: Γ) l .reg := .slet (.lam k) b.wk
  have ha := (LTyR.arr A Q₁ φ₁).supports_post γ
  have pa := (va γ).holds.frame hW ha ((P₂.star F).supports γ)
  have sa := supports_starPost ha ((P₂.star F).supports γ)
  rw [Set.union_self] at sa
  have assoc : ((P₁.star P₂).star F).sat γ ⊆ (P₁.star (P₂.star F)).sat γ := by
    rintro _ ⟨_, f, ⟨u, v, hu, hv, j⟩, hf, j'⟩
    obtain ⟨vf, jv, ju⟩ := join_assoc j j'
    exact ⟨u, vf, hu, ⟨v, f, hv, hf, jv⟩, ju⟩
  refine Machine.HoldsL.mono (Machine.Holds.bindL e n hW (a.supports_den γ)
    ((RTm.lam K).funSupports_den γ) sa (L.supports_post γ) L.fx_inv pa fun x => ?_) assoc
  let δ : I.env (A :: Γ) := (γ, x)
  have hb := (LTyR.arr B Q₂ φ₂).supports_post γ
  have pb := (vb γ).holds.frame hW hb ((Q₁.star F.wk).supports δ)
  have sb := supports_starPost hb ((Q₁.star F.wk).supports δ)
  rw [← Finset.coe_union] at sb
  change I.M.HoldsL _ _ _ ((b.wk.den δ).bind ((RTm.lam k).den δ)) _ _ _
  rw [show b.wk.den δ = b.den γ from RTm.den_wk b γ x]
  refine Machine.HoldsL.mono (Machine.Holds.bindL e n hW (b.supports_den γ)
    ((RTm.lam k).funSupports_den δ) sb (L.supports_post γ) L.fx_inv
    (pb.monoD Finset.subset_union_left) fun y => ?_) ?_
  · have hk := vk ((γ, x), y)
    rw [LTyR.post_wk, LTyR.post_wk, LTyR.fx_wk, LTyR.fx_wk, supp_cons (I := I) (A := B) δ y, supp_cons (I := I) (A := A) γ x] at hk
    apply hk.mono
    rintro _ ⟨v, _, hv, ⟨u, f, hu, hf, j⟩, j'⟩
    obtain ⟨vu, jvu, jf⟩ := join_assoc' j' j
    exact par_post_sub (φ₁ := φ₁) (φ₂ := φ₂) γ (x, y)
      ⟨vu, f, ⟨u, v, join_comm jvu, hu, hv⟩, hf, jf⟩
  · rintro _ ⟨u, _, hu, ⟨v, f, hv, hf, j⟩, j'⟩
    obtain ⟨uv, juv, jf⟩ := join_assoc' j' j
    obtain ⟨uf, juf, jv⟩ := join_assoc (join_comm juv) jf
    exact ⟨v, uf, hv, ⟨u, f, hu, hf, juf⟩, jv⟩

include hE hI hW progress in
theorem par_valid {m : Mode} {L : LTyR I Γ l} {ε₁ ε₂ ε : Fx}
    (va : ValidReg m (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m (.arr B Q₂ φ₂) b P₂ ε₂)
    (na : NoInhale a) (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr)
    (vk : ValidReg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg m L (.par a b k) ((P₁.star P₂).star F) (ε₁.both (ε₂.both ε)) := by
  have mode : ValidReg m L (.par a b k) ((P₁.star P₂).star F) Fx.none := by
    cases m with
    | part => exact ValidReg.par hE hW va vb ta tb vk
    | tot => exact par_total hE hI hW progress va vb na nb ta tb vk
  exact ValidReg.eqEffect hE hW mode
    (agree_ordered hE hI hW progress va vb na ta tb
      (AgreeReg.refl _ _) (AgreeReg.refl _ _) (AgreeReg.refl _ _))
    (ordered_valid hE hI hW va vb vk).forget

include hE hI hW progress in
theorem par_comm {m₁ m₂ : Mode} {ε₁ ε₂ : Fx}
    (va : ValidReg m₁ (.arr A Q₁ φ₁) a P₁ ε₁) (vb : ValidReg m₂ (.arr B Q₂ φ₂) b P₂ ε₂)
    (nb : NoInhale b) (ta : a.Thr) (tb : b.Thr) (k : RTm I (B :: A :: Γ) l .reg) (F : Assn I Γ) :
    AgreeReg (.par a b k) (.par b a (k.ren Ren.swap)) ((P₁.star P₂).star F) := by
  have rev := agree_ordered hE hI hW progress (F := F) vb va nb tb ta
    (AgreeReg.refl _ _) (AgreeReg.refl _ _) (AgreeReg.refl (k.ren Ren.swap) _)
  apply AgreeReg.trans _ (rev.symm.conseq ?_)
  · intro γ
    have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
    have n := Machine.withGhost_noInvent (El := TyDen I.base) hI hW
    have thread := Machine.Thread.inter I.sch e hW (I.tAct_persAct hW) (Or.inr rfl)
      (va.thread ta γ) (vb.thread tb γ)
    obtain ⟨_, hs⟩ := thread.sup
    obtain ⟨_, hq⟩ := thread.supQ
    have hp := I.sch.agree_inter_seq_ghost hE hI hW progress (ta γ)
      (local_of_noInhale nb tb γ) (va.typ γ) (vb.typ γ) (a.supports_den γ) (b.supports_den γ)
    have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
        (fun y : I.ty B => (a.den γ).bind fun x => Tree.ret (x, y)) := by
      intro π hπ y
      change π • ((a.den γ).bind fun x => Tree.ret (x, y)) = _
      rw [Tree.smul_bind, a.supports_den γ π hπ]
      congr 1
      funext x
      rw [Tree.smul_ret, Prod.smul_mk, smul_inv_smul]
    have hs' := Tree.supports_bind (b.supports_den γ) hd
    rw [Set.union_self] at hs'
    have h := Machine.Agree.bind e n hs hs' (cont_sup γ k) (cont_sup γ k) hq thread.triple hp
      (fun _ => Machine.Agree.refl _ _)
    simp only [Tree.bind_assoc, Tree.ret_bind] at h
    rw [den_ordered]
    have swap : (fun y : I.ty B => (a.den γ).bind fun x => (k.ren Ren.swap).den ((γ, y), x)) =
        fun y => (a.den γ).bind fun x => k.den ((γ, x), y) := by
      funext y
      congr 1
      funext x
      exact k.den_swap γ x y
    rw [swap]
    exact h.frame (F.sat γ)
  · rintro γ _ ⟨u, f, ⟨x, y, hx, hy, j⟩, hf, j'⟩
    exact ⟨u, f, ⟨y, x, hy, hx, join_comm j⟩, hf, j'⟩

end Silmaril.SSA.SpawnLaws.Proofs
