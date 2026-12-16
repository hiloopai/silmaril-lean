module

public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostComm.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem ModelD16.proof_renEnv_swap {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    I.renEnv (Ren.swap (A := A) (B := B)) (((γ, b), a) : I.env (A :: B :: Γ)) = ((γ, a), b) :=
  I.env_ext fun C x => by
    rw [I.var_renEnv]
    cases x with
    | z => rfl
    | s x =>
      cases x with
      | z => rfl
      | s x => rfl

theorem RTmD16.proof_den_swap {A B : S.Ty} (r : RTmD16 I (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) := by
  rw [RTmD16.den_ren, I.proof_renEnv_swap]

theorem proof_fam_wkD16 {A B : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) (b : I.ty B) :
    (P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)) = P.fam γ := by
  rw [RTmD16.fam_ren, I.renEnv_wk]

theorem proof_funSupports_cont₂D16 {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : RTmD16 I (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) := by
  intro π hπ p
  have h : π • r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) =
      r.den (π • (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ))) := RTmD16.den_smul π r _
  rw [h]
  show r.den ((π • γ, π • j₁ p.1), π • j₂ p.2) = r.den ((γ, j₁ (π • p.1)), j₂ (π • p.2))
  rw [smul_eq_of_fixes_supp hπ, hj₁, hj₂]

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_agree_twoD16 {L : LTyRD16 I Γ l} {lhs rhs : RTmD16 I Γ l .reg} {R : AssnD16 I Γ} {ε ε' : Fx}
    (hl : ValidRegD16 .part L lhs R ε) (hr : ValidRegD16 .part L rhs R ε') (γ : I.env Γ)
    {Z : Type} [Nominal 𝔸 Z] {a b : I.sig.Act} {f : I.sig.R a → I.sig.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {k : Z → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two a b f) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b a fun y x => f x y) k)
    (hex : ∀ w o, I.M.ExitsTo (Machine.two a b f) w o ↔
      I.M.ExitsTo (Machine.two b a fun y x => f x y) w o) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) := by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have h1 := fun h hh g w hj => ((hl γ).triple h hh g w hj).1
  have h2 := fun h hh g w hj => ((hr γ).triple h hh g w hj).1
  rw [e₁] at h1 ⊢
  rw [e₂] at h2 ⊢
  exact Machine.Agree.two_comm hM hN hf hk h1 h2 hex

theorem AgreeRegD16.proof_inhaleInhale {L : LTyRD16 I Γ l} {A B : S.Ty} {P : AssnD16 I (A :: Γ)}
    {Q : AssnD16 I (B :: Γ)} {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (B :: A :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  refine proof_agree_twoD16 hE hI hW1 hl hr γ
    (a := inhA (actSigOf S I.base) A (P.fam γ)) (b := inhA (actSigOf S I.base) B (Q.fam γ))
    (f := fun (x : I.ty A) (y : I.ty B) => (x, y)) (fun _ _ _ => rfl)
    (proof_funSupports_cont₂D16 r γ id id (fun _ _ => rfl) fun _ _ => rfl) ?_ ?_ fun w o =>
      ⟨exitsTo_inhale_comm hW1 hM hN _ _ (fun _ _ _ => rfl),
        exitsTo_inhale_comm hW1 hM hN _ _ (f := fun (y : I.ty B) (x : I.ty A) => (x, y))
          (fun _ _ _ => rfl)⟩
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale A (P.fam γ)) (fun a => Tree.bind
      (I.inhale B ((Q.ren Ren.wk.lift).fam ((γ, a) : I.env (A :: Γ)))) fun b => r.den ((γ, a), b)) = _
    congr 1
    funext a
    rw [proof_fam_wkD16]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale B (Q.fam γ)) (fun b => Tree.bind
      (I.inhale A ((P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)))) fun a =>
        (r.ren Ren.swap).den ((γ, b), a)) = _
    congr 1
    funext b
    rw [proof_fam_wkD16]
    congr 1
    funext a
    exact RTmD16.proof_den_swap r γ a b

theorem AgreeRegD16.proof_exhaleExhale {L : LTyRD16 I Γ l} {A B : S.Ty} {P : AssnD16 I (A :: Γ)}
    {Q : AssnD16 I (B :: Γ)} {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (B :: A :: Γ) l .reg}
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate)
    (hl : ValidRegD16 .part L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  refine proof_agree_twoD16 hE hI hW1 hl hr γ
    (a := exhA (actSigOf S I.base) A (P.fam γ)) (b := exhA (actSigOf S I.base) B (Q.fam γ))
    (f := fun (x : I.ty A) (y : I.ty B) => (x, y)) (fun _ _ _ => rfl)
    (proof_funSupports_cont₂D16 r γ id id (fun _ _ => rfl) fun _ _ => rfl) ?_ ?_ fun w o =>
      ⟨exitsTo_exhale_comm hW1 hM hN (hdP γ) (hdQ γ) (fun _ _ _ => rfl),
        exitsTo_exhale_comm hW1 hM hN (hdQ γ) (hdP γ)
          (f := fun (y : I.ty B) (x : I.ty A) => (x, y)) (fun _ _ _ => rfl)⟩
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale A (P.fam γ)) (fun a => Tree.bind
      (I.exhale B ((Q.ren Ren.wk.lift).fam ((γ, a) : I.env (A :: Γ)))) fun b => r.den ((γ, a), b)) = _
    congr 1
    funext a
    rw [proof_fam_wkD16]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale B (Q.fam γ)) (fun b => Tree.bind
      (I.exhale A ((P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)))) fun a =>
        (r.ren Ren.swap).den ((γ, b), a)) = _
    congr 1
    funext b
    rw [proof_fam_wkD16]
    congr 1
    funext a
    exact RTmD16.proof_den_swap r γ a b

theorem proof_agree_new_commD16 {L : LTyRD16 I Γ l} {lhs rhs : RTmD16 I Γ l .reg} {R : AssnD16 I Γ} {ε ε' : Fx}
    (hl : ValidRegD16 .part L lhs R ε) (hr : ValidRegD16 .part L rhs R ε') (γ : I.env Γ)
    (b : I.sig.Act) {k : 𝔸 × I.sig.R b → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W) b
      fun x y => (x, y)) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W)
      fun y x => (x, y)) k) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  proof_agree_twoD16 hE hI hW1 hl hr γ (fun _ _ _ => rfl) hk e₁ e₂ fun w o =>
    exitsTo_new_comm (Machine.withGhost_equivariant (El := TyDen I.base) hE)
      (Machine.withGhost_noInvent (El := TyDen I.base) hI hW1) b (fun _ _ _ => rfl) w o

theorem AgreeRegD16.proof_newCommOp {L : LTyRD16 I Γ l} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (S.etrg f :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.op f v.wk r)) R ε)
    (hr : ValidRegD16 .part L (.op f v (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R := fun γ => by
  refine proof_agree_new_commD16 hE hI hW1 hl hr γ
    (ActSig.Act.mk (S := I.sig) (.inl f) (I.val v γ))
    (proof_funSupports_cont₂D16 r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : 𝔸 => Tree.bind
      (I.act f (I.val v.wk ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (S.etrg f :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [I.val_ren, I.renEnv_wk]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.act f (I.val v γ)) (fun y => Tree.bind I.new fun x : 𝔸 =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: S.etrg f :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTmD16.proof_den_swap r γ (I.ofName x) y

theorem AgreeRegD16.proof_newCommInhale {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.inhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.inhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine proof_agree_new_commD16 hE hI hW1 hl hr γ (inhA (actSigOf S I.base) A (P.fam γ))
    (proof_funSupports_cont₂D16 r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : 𝔸 => Tree.bind
      (I.inhale A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [proof_fam_wkD16]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.inhale A (P.fam γ)) (fun y => Tree.bind I.new fun x : 𝔸 =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTmD16.proof_den_swap r γ (I.ofName x) y

theorem AgreeRegD16.proof_newCommExhale {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.exhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.exhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine proof_agree_new_commD16 hE hI hW1 hl hr γ (exhA (actSigOf S I.base) A (P.fam γ))
    (proof_funSupports_cont₂D16 r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : 𝔸 => Tree.bind
      (I.exhale A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [proof_fam_wkD16]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.exhale A (P.fam γ)) (fun y => Tree.bind I.new fun x : 𝔸 =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTmD16.proof_den_swap r γ (I.ofName x) y

theorem AgreeRegD16.proof_newCommObserve {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.observe A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.observe A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (.new (r.ren Ren.swap))) R :=
  fun γ => by
  refine proof_agree_new_commD16 hE hI hW1 hl hr γ (obsA (actSigOf S I.base) A (P.fam γ))
    (proof_funSupports_cont₂D16 r γ I.ofName id (fun π x => I.ofName_smul π x) fun _ _ => rfl) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun x : 𝔸 => Tree.bind
      (I.observe A ((P.ren Ren.wk.lift).fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        r.den (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ))) = _
    congr 1
    funext x
    rw [proof_fam_wkD16]
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind (I.observe A (P.fam γ)) (fun y => Tree.bind I.new fun x : 𝔸 =>
      (r.ren Ren.swap).den (((γ, y), I.ofName x) : I.env (.base I.loc :: A :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTmD16.proof_den_swap r γ (I.ofName x) y

theorem AgreeRegD16.proof_newCommNew {L : LTyRD16 I Γ l} {R : AssnD16 I Γ} {ε ε' : Fx}
    {r : RTmD16 I (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.new r)) R ε)
    (hr : ValidRegD16 .part L (.new (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.new r)) (.new (.new (r.ren Ren.swap))) R := fun γ => by
  refine proof_agree_new_commD16 hE hI hW1 hl hr γ (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (proof_funSupports_cont₂D16 r γ I.ofName I.ofName (fun π x => I.ofName_smul π x)
      fun π x => I.ofName_smul π x) ?_ ?_
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    rfl
  · refine Eq.trans ?_ (Machine.two_bind _).symm
    show Tree.bind I.new (fun y : 𝔸 => Tree.bind I.new fun x : 𝔸 =>
      (r.ren Ren.swap).den (((γ, I.ofName y), I.ofName x) :
        I.env (.base I.loc :: .base I.loc :: Γ))) = _
    congr 1
    funext y
    congr 1
    funext x
    exact RTmD16.proof_den_swap r γ (I.ofName x) (I.ofName y)

end

end Ref

end SSA
