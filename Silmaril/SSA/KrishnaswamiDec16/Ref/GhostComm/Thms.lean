module

public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.GhostComm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostComm.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem ModelD16.renEnv_swap {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    I.renEnv (Ren.swap (A := A) (B := B)) (((γ, b), a) : I.env (A :: B :: Γ)) = ((γ, a), b) :=
  ModelD16.proof_renEnv_swap γ a b

theorem RTmD16.den_swap {A B : S.Ty} (r : RTmD16 I (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) :=
  RTmD16.proof_den_swap r γ a b

theorem fam_wkD16 {A B : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) (b : I.ty B) :
    (P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)) = P.fam γ :=
  proof_fam_wkD16 P γ b

/-- The continuation after two steps is supported by the names of the environment. -/
theorem funSupports_cont₂D16 {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : RTmD16 I (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_cont₂D16 r γ j₁ j₂ hj₁ hj₂

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- Two regions that are the two orders of two steps before one continuation. -/
theorem agree_twoD16 {L : LTyRD16 I Γ l} {lhs rhs : RTmD16 I Γ l .reg} {R : AssnD16 I Γ} {ε ε' : Fx}
    (hl : ValidRegD16 .part L lhs R ε) (hr : ValidRegD16 .part L rhs R ε') (γ : I.env Γ)
    {Z : Type} [Nominal 𝔸 Z] {a b : I.sig.Act} {f : I.sig.R a → I.sig.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {k : Z → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two a b f) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b a fun y x => f x y) k)
    (hex : ∀ w o, I.M.ExitsTo (Machine.two a b f) w o ↔
      I.M.ExitsTo (Machine.two b a fun y x => f x y) w o) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  proof_agree_twoD16 hE hI hW1 hl hr γ hf hk e₁ e₂ hex

/-- inhale-inhale -/
theorem AgreeRegD16.inhaleInhale {L : LTyRD16 I Γ l} {A B : S.Ty} {P : AssnD16 I (A :: Γ)}
    {Q : AssnD16 I (B :: Γ)} {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (B :: A :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_inhaleInhale hE hI hW1 hl hr

/-- exhale-exhale -/
theorem AgreeRegD16.exhaleExhale {L : LTyRD16 I Γ l} {A B : S.Ty} {P : AssnD16 I (A :: Γ)}
    {Q : AssnD16 I (B :: Γ)} {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (B :: A :: Γ) l .reg}
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate)
    (hl : ValidRegD16 .part L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_exhaleExhale hE hI hW1 hdP hdQ hl hr

/-- `new` and a step `b`, in either order, before one continuation. -/
theorem agree_new_commD16 {L : LTyRD16 I Γ l} {lhs rhs : RTmD16 I Γ l .reg} {R : AssnD16 I Γ} {ε ε' : Fx}
    (hl : ValidRegD16 .part L lhs R ε) (hr : ValidRegD16 .part L rhs R ε') (γ : I.env Γ)
    (b : I.sig.Act) {k : 𝔸 × I.sig.R b → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W) b
      fun x y => (x, y)) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W)
      fun y x => (x, y)) k) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  proof_agree_new_commD16 hE hI hW1 hl hr γ b hk e₁ e₂

/-- new-commute, for an action -/
theorem AgreeRegD16.newCommOp {L : LTyRD16 I Γ l} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (S.etrg f :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.op f v.wk r)) R ε)
    (hr : ValidRegD16 .part L (.op f v (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_newCommOp hE hI hW1 hl hr

/-- new-commute, for `inhale` -/
theorem AgreeRegD16.newCommInhale {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.inhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.inhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_newCommInhale hE hI hW1 hl hr

/-- new-commute, for `exhale` -/
theorem AgreeRegD16.newCommExhale {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.exhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.exhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_newCommExhale hE hI hW1 hl hr

/-- new-commute, for `observe` -/
theorem AgreeRegD16.newCommObserve {L : LTyRD16 I Γ l} {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {R : AssnD16 I Γ} {ε ε' : Fx} {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.observe A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidRegD16 .part L (.observe A P (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (.new (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_newCommObserve hE hI hW1 hl hr

/-- new-commute, for `new` -/
theorem AgreeRegD16.newCommNew {L : LTyRD16 I Γ l} {R : AssnD16 I Γ} {ε ε' : Fx}
    {r : RTmD16 I (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hl : ValidRegD16 .part L (.new (.new r)) R ε)
    (hr : ValidRegD16 .part L (.new (.new (r.ren Ren.swap))) R ε') :
    AgreeRegD16 (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  AgreeRegD16.proof_newCommNew hE hI hW1 hl hr

end

end Ref

end SSA
