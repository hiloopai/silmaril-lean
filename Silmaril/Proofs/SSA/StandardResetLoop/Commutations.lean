module

public import Silmaril.Proofs.SSA.StandardResetLoop.Congruence

/-! The bit and ban commute for independent actions.
Adapted from Neel Krishnaswami’s Ref/GhostComm and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {Γ : Ctx sig} {k k' l : sig.LTy}

private theorem two_colors {Z : Type} (a b : A) (f : I.sig.R a → I.sig.R b → Z) (i) :
    Script (Machine.two a b f) i (¬ Banned a ∧ ¬ Banned b) (next b (next a i)) := by
  have h := (Script.op a i).bind fun x => (Script.op b (next a i)).bind
    fun y => Script.ret (f x y) (next b (next a i))
  rw [and_true] at h
  exact h

theorem agree_two {lhs rhs : RTm I Γ l .reg} {R : Assn I Γ} (γ : I.env Γ)
    {Z : Type} [Nominal ℕ Z] {a b : I.sig.Act} {f : I.sig.R a → I.sig.R b → Z}
    (hf : ∀ (π : FinPerm ℕ) x y, π • f x y = f (π • x) (π • y)) {k : Z → I.T (I.lab l)}
    {sk : Finset ℕ} (hk : FunSupports (↑sk : Set ℕ) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two a b f) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b a fun y x => f x y) k)
    (hex : ∀ w o, I.M.ExitsTo (Machine.two a b f) w o ↔
      I.M.ExitsTo (Machine.two b a fun y x => f x y) w o) :
    Same (lhs.den γ) (rhs.den γ) (R.sat γ) := by
  rw [e₁,e₂]
  refine Same.prefix ?_ hk
  intro _ _ _ w _
  have left := two_colors a b f
  have right := two_colors b a (fun y x => f x y)
  refine ⟨iff_of_false ((left false).1 w) ((right false).1 w),?_⟩
  intro i D P p
  have comm : next a (next b i) = next b (next a i) := by
    unfold next
    split <;> split <;> rfl
  rw [(left i).2,(right i).2,comm,and_comm (a := ¬ Banned b)]
  exact and_congr_right fun _ => raw_eq (supports_two hf)
    (supports_two (a := b) (b := a) (fun π y x => hf π x y)) (hex w) p

theorem AR.inhaleInhale {A B : sig.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg} :
    AR (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := fun γ => by
  refine agree_two (R := R) γ
    (a := inhA (actSigOf sig I.base) A (P.fam γ)) (b := inhA (actSigOf sig I.base) B (Q.fam γ))
    (f := fun (x : I.ty A) (y : I.ty B) => (x, y)) (fun _ _ _ => rfl)
    (funSupports_cont₂ r γ id id (fun _ _ => rfl) fun _ _ => rfl) ?_ ?_ fun w o =>
      ⟨exitsTo_inhale_comm w1 (withGhost_equivariant equivariant) (withGhost_noInvent noInvent w1) _ _ (fun _ _ _ => rfl),
        exitsTo_inhale_comm w1 (withGhost_equivariant equivariant) (withGhost_noInvent noInvent w1) _ _ (f := fun (y : I.ty B) (x : I.ty A) => (x, y))
          (fun _ _ _ => rfl)⟩
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale A (P.fam γ)) (fun a => Tree.bind
      (I.inhale B ((Q.ren Ren.wk.lift).fam ((γ, a) : I.env (A :: Γ)))) fun b => r.den ((γ, a), b)) = _
    congr 1
    funext a
    rw [fam_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale B (Q.fam γ)) (fun b => Tree.bind
      (I.inhale A ((P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)))) fun a =>
        (r.ren Ren.swap).den ((γ, b), a)) = _
    congr 1
    funext b
    rw [fam_wk]
    congr 1
    funext a
    exact RTm.den_swap r γ a b

theorem AR.exhaleExhale {A B : sig.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg}
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate) :
    AR (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := fun γ => by
  refine agree_two (R := R) γ
    (a := exhA (actSigOf sig I.base) A (P.fam γ)) (b := exhA (actSigOf sig I.base) B (Q.fam γ))
    (f := fun (x : I.ty A) (y : I.ty B) => (x, y)) (fun _ _ _ => rfl)
    (funSupports_cont₂ r γ id id (fun _ _ => rfl) fun _ _ => rfl) ?_ ?_ fun w o =>
      ⟨exitsTo_exhale_comm w1 (withGhost_equivariant equivariant) (withGhost_noInvent noInvent w1) (hdP γ) (hdQ γ) (fun _ _ _ => rfl),
        exitsTo_exhale_comm w1 (withGhost_equivariant equivariant) (withGhost_noInvent noInvent w1) (hdQ γ) (hdP γ)
          (f := fun (y : I.ty B) (x : I.ty A) => (x, y)) (fun _ _ _ => rfl)⟩
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale A (P.fam γ)) (fun a => Tree.bind
      (I.exhale B ((Q.ren Ren.wk.lift).fam ((γ, a) : I.env (A :: Γ)))) fun b => r.den ((γ, a), b)) = _
    congr 1
    funext a
    rw [fam_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale B (Q.fam γ)) (fun b => Tree.bind
      (I.exhale A ((P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)))) fun a =>
        (r.ren Ren.swap).den ((γ, b), a)) = _
    congr 1
    funext b
    rw [fam_wk]
    congr 1
    funext a
    exact RTm.den_swap r γ a b

theorem agree_new_comm {lhs rhs : RTm I Γ l .reg} {R : Assn I Γ} (γ : I.env Γ)
    (b : I.sig.Act) {k : ℕ × I.sig.R b → I.T (I.lab l)}
    {sk : Finset ℕ} (hk : FunSupports (↑sk : Set ℕ) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two (newA ℕ (actSigOf sig I.base) (TyDen I.base) W) b
      fun x y => (x, y)) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b (newA ℕ (actSigOf sig I.base) (TyDen I.base) W)
      fun y x => (x, y)) k) :
    Same (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  agree_two (R := R) γ (fun _ _ _ => rfl) hk e₁ e₂ fun w o =>
    exitsTo_new_comm (withGhost_equivariant equivariant) (withGhost_noInvent noInvent w1) b (fun _ _ _ => rfl) w o

theorem AR.newCommOp {f : sig.EOp} {v : Tm sig .pure Γ (sig.esrc f)}
    {R : Assn I Γ} {r : RTm I (sig.etrg f :: .base I.loc :: Γ) l .reg} :
    AR (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R := fun γ => by
  refine agree_new_comm (R := R) γ
    (ActSig.Act.mk (S := I.sig) (.inl f) (I.val v γ))
    (funSupports_cont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : ℕ => Tree.bind
      (I.act f (I.val v.wk ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (sig.etrg f :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [I.val_ren, I.renEnv_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.act f (I.val v γ)) (fun y => Tree.bind I.new fun x : ℕ =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: sig.etrg f :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTm.den_swap r γ (I.ofName x) y

theorem AR.newCommInhale {A : sig.Ty} {P : Assn I (A :: Γ)}
    {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
    AR (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine agree_new_comm (R := R) γ (inhA (actSigOf sig I.base) A (P.fam γ))
    (funSupports_cont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : ℕ => Tree.bind
      (I.inhale A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [fam_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale A (P.fam γ)) (fun y => Tree.bind I.new fun x : ℕ =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTm.den_swap r γ (I.ofName x) y

theorem AR.newCommExhale {A : sig.Ty} {P : Assn I (A :: Γ)}
    {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
    AR (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine agree_new_comm (R := R) γ (exhA (actSigOf sig I.base) A (P.fam γ))
    (funSupports_cont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : ℕ => Tree.bind
      (I.exhale A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [fam_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale A (P.fam γ)) (fun y => Tree.bind I.new fun x : ℕ =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTm.den_swap r γ (I.ofName x) y

theorem AR.newCommObserve {A : sig.Ty} {P : Assn I (A :: Γ)}
    {R : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg} :
    AR (.new (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine agree_new_comm (R := R) γ (obsA (actSigOf sig I.base) A (P.fam γ))
    (funSupports_cont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : ℕ => Tree.bind
      (I.observe A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [fam_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.observe A (P.fam γ)) (fun y => Tree.bind I.new fun x : ℕ =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTm.den_swap r γ (I.ofName x) y

theorem AR.newCommNew {R : Assn I Γ}
    {r : RTm I (.base I.loc :: .base I.loc :: Γ) l .reg} :
    AR (.new (.new r)) (.new (.new (r.ren Ren.swap))) R := fun γ => by
  refine agree_new_comm (R := R) γ (newA ℕ (actSigOf sig I.base) (TyDen I.base) W)
    (funSupports_cont₂ r γ I.ofName I.ofName (fun π x => I.ofName_smul π x)
      fun π x => I.ofName_smul π x) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun y : ℕ => Tree.bind I.new fun x : ℕ =>
      (r.ren Ren.swap).den (((γ, I.ofName y), I.ofName x) :
        I.env (.base I.loc :: .base I.loc :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTm.den_swap r γ (I.ofName x) (I.ofName y)

end SSA.StandardResetLoop.Proofs
