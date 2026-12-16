module

public import Silmaril.SSA.RestrictiveExits.Realizes
public import Silmaril.Proofs.SSA.RestrictiveExits.Guard

/-! Intersect the backwards precondition with a property of machine returns.
Quantifying over the remaining continuation makes the loop step compositional. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {X Y : Type} [Nominal 𝔸 X]

def tree : {p : S.CTy} → CTm T Γ l p → I.env Γ → I.lab (shape p) → T.Tr (I.lab l)
  | .reg, r, γ, _ => r.den γ
  | .lab _, t, γ, e => t.den γ e

def returns (C : Family T X) (c : T.Tr X) (w : Owned T) : Prop :=
  ∃ D, I.Mt.EndsIn (fun _ => {y | ((y.2, w.1.2), w.2) ∈ C y.1}) D c w.1.1

def refineBy (C : Family T X) (k : Y → T.Tr X) (Q : Family T Y) : Family T Y :=
  fun y => {w | w ∈ Q y ∧ returns C (k y) w}

private theorem step {f : S.EOp} (ok : Realizes Sg f) {a g x}
    {q q' d w w' : Owned T} (pre : q ∈ liftS ((Sg.sp f).pre a g))
    (post : q' ∈ liftS ((Sg.sp f).post a g x)) (j : Join q d w) (j' : Join q' d w')
    {k : I.ty (S.etrg f) → T.Tr X} {C : Family T X}
    (h : returns C (Tree.bind (Tree.thrF (I.act f a)) k) w) : returns C (k x) w' := by
  obtain ⟨D, h⟩ := h
  have act : I.Mt.ActStep ⟨.inl f, a⟩ w.1.1 ∅ x w'.1.1 := by
    unfold Machine.ActStep Model.Mt Machine.withGhostT
    rw [Machine.only_step_of trivial]
    exact ok _ _ _ _ _ _ _ _ pre.1 post.1 j.1.1 j'.1.1
  erw [Model.act, actT, Tree.op, Tree.thrF_node_mk, Tree.bind_node] at h
  have h' := h.step (join_emp _) act (Finset.disjoint_empty_left D) (join_emp _)
  have tok : w.1.2 = w'.1.2 := join_func j.1.2 ((post.2.1.trans pre.2.1.symm) ▸ j'.1.2)
  have obs : w.2 = w'.2 := join_func j.2 ((post.2.2.trans pre.2.2.symm) ▸ j'.2)
  erw [tok, obs, Tree.thrF_ret, Tree.ret_bind] at h'
  exact ⟨_, h'⟩

theorem pull (C : Family T X) (t : CTm T Γ l p) (ok : enabled (Realizes Sg) t)
    (γ : I.env Γ) (k : I.lab l → T.Tr X) (Q : Family T (I.lab l)) :
    refineBy C (fun e => Tree.bind (tree t γ e) k) (wp Sg B t γ Q) ≤
    wp Sg B t γ (refineBy C k Q) := by
  induction t with
  | stoup => simp only [tree, CTm.den, Tree.ret_bind, wp]; exact le_rfl
  | fst _ ih => exact fun e => ih ok γ k Q (.inl e)
  | snd _ ih => exact fun e => ih ok γ k Q (.inr e)
  | top => exact fun e => e.elim
  | pair _ _ ih ik =>
    intro e
    cases e with
    | inl e => exact ih ok.1 γ k Q e
    | inr e => exact ik ok.2 γ k Q e
  | app _ v ih => exact fun _ => ih ok γ k Q (I.val v γ)
  | lam _ ih => exact fun e => ih ok (γ,e) k Q ()
  | let_ v _ ih => exact ih ok (γ,I.val v γ) k Q
  | letpair v _ ih => exact ih ok ((γ,(I.val v γ).1),(I.val v γ).2) k Q
  | case v r s ih ik =>
    simp only [wp, tree, CTm.den]
    cases I.val v γ with
    | inl a => exact ih ok.1 (γ,a) k Q
    | inr b => exact ik ok.2 (γ,b) k Q
  | abort v => exact (I.val v γ).elim
  | op f v r ih =>
    rintro _ w ⟨⟨g,z,q,d,hq,hd,hj⟩, h⟩
    refine ⟨g,z,q,d,hq,?_,hj⟩
    intro x hx q' hq' u hu
    simp only [tree, CTm.den, Tree.bind_assoc] at h
    exact ih ok.2 (γ,x) k Q () ⟨hd x hx q' hq' u hu, step ok.1 hq hq' hj hu h⟩
  | @slet _ _ _ p t u ih ik =>
    rintro e w ⟨hw, h⟩
    have h' : returns C (Tree.bind (tree u γ e) fun a => Tree.bind (t.den γ a) k) w := by
      cases p <;> simpa only [tree, CTm.den, Tree.bind_assoc] using h
    exact mono u γ (ih ok.1 γ k Q) e (ik ok.2 γ _ _ e ⟨hw, h'⟩)
  | fix s t ih ik =>
    rintro e w ⟨⟨M, hM, hm⟩, h⟩
    let exit := fun a => Tree.bind (s.den γ a) k
    let loop := fun a => Tree.bind (Tree.dagger (t.den γ) a) exit
    refine ⟨refineBy C loop M, ?_, hm, ?_⟩
    · rintro b u ⟨hb, hu⟩
      have eq : loop b = Tree.bind (t.den γ b) (Sum.elim exit loop) := by
        dsimp only [loop]
        rw [Tree.dagger_fix, Tree.bind_assoc]
        congr 1
        funext x
        cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind]
      rw [eq] at hu
      refine mono t γ ?_ b (ik ok.2 γ (Sum.elim exit loop) _ b ⟨hM b hb, hu⟩)
      rintro (x|y)
      · exact ih ok.1 γ k Q x
      · exact le_rfl
    · simpa only [tree, CTm.den, Tree.bind_assoc] using h
  | _ => exact fun _ _ _ => trivial

end Silmaril.SSA.RestrictiveExits.Proofs
