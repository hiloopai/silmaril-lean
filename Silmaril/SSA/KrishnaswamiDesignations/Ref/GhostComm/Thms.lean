module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostComm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.GhostLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.GhostComm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/GhostComm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

theorem Interpretation.renEnv_swap {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (b : I.ty B) :
    I.renEnv (Ren.swap (A := A) (B := B)) (((γ, b), a) : I.env (A :: B :: Γ)) = ((γ, a), b) :=
  Interpretation.proof_renEnv_swap γ a b

variable {I : Model 𝔸 𝒟 W}

theorem RTm.den_swap {A B : S.Ty} (r : RTm I♭ (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) :=
  RTm.proof_den_swap r γ a b

theorem fam_wk {A B : S.Ty} (P : Assn I♭ (A :: Γ)) (γ : I.env Γ) (b : I.ty B) :
    (P.ren Ren.wk.lift).fam ((γ, b) : I.env (B :: Γ)) = P.fam γ :=
  proof_fam_wk P γ b

/-- The continuation after two steps is supported by the names of the environment. -/
theorem funSupports_cont₂ {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : RTm I♭ (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) :=
  proof_funSupports_cont₂ r γ j₁ j₂ hj₁ hj₂

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- Two regions that are the two orders of two steps before one continuation. -/
theorem agree_two {L : LTyR I♭ Γ l} {lhs rhs : RTm I♭ Γ l .reg} {R : Assn I♭ Γ} {ε ε' : Fx}
    (hl : ValidReg .part L lhs R ε) (hr : ValidReg .part L rhs R ε') (γ : I.env Γ)
    {Z : Type} [Nominal 𝔸 Z] {a b : I.sig.Act} {f : I.sig.R a → I.sig.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {k : Z → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two a b f) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b a fun y x => f x y) k)
    (hex : ∀ w o, I.M.ExitsTo (Machine.two a b f) w o ↔
      I.M.ExitsTo (Machine.two b a fun y x => f x y) w o) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  proof_agree_two hE hI hW1 hl hr γ hf hk e₁ e₂ hex

/-- inhale-inhale -/
theorem AgreeReg.inhaleInhale {L : LTyR I♭ Γ l} {A B : S.Ty} {P : Assn I♭ (A :: Γ)}
    {Q : Assn I♭ (B :: Γ)} {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (B :: A :: Γ) l .reg}
    (hl : ValidReg .part L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidReg .part L (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeReg (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeReg.proof_inhaleInhale hE hI hW1 hl hr

/-- exhale-exhale -/
theorem AgreeReg.exhaleExhale {L : LTyR I♭ Γ l} {A B : S.Ty} {P : Assn I♭ (A :: Γ)}
    {Q : Assn I♭ (B :: Γ)} {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (B :: A :: Γ) l .reg}
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate)
    (hl : ValidReg .part L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r)) R ε)
    (hr : ValidReg .part L (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R ε') :
    AgreeReg (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R :=
  AgreeReg.proof_exhaleExhale hE hI hW1 hdP hdQ hl hr

/-- `new` and a step `b`, in either order, before one continuation. -/
theorem agree_new_comm {L : LTyR I♭ Γ l} {lhs rhs : RTm I♭ Γ l .reg} {R : Assn I♭ Γ} {ε ε' : Fx}
    (hl : ValidReg .part L lhs R ε) (hr : ValidReg .part L rhs R ε') (γ : I.env Γ)
    (b : I.sig.Act) {k : 𝔸 × I.sig.R b → I.T (I.lab l)}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k)
    (e₁ : lhs.den γ = Tree.bind (Machine.two (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W) b
      fun x y => (x, y)) k)
    (e₂ : rhs.den γ = Tree.bind (Machine.two b (newA 𝔸 (actSigOf S I.base) (TyDen I.base) W)
      fun y x => (x, y)) k) :
    I.M.Agree (lhs.den γ) (rhs.den γ) (R.sat γ) :=
  proof_agree_new_comm hE hI hW1 hl hr γ b hk e₁ e₂

/-- new-commute, for an action -/
theorem AgreeReg.newCommOp {L : LTyR I♭ Γ l} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (S.etrg f :: .base I.loc :: Γ) l .reg}
    (hl : ValidReg .part L (.new (.op f v.wk r)) R ε)
    (hr : ValidReg .part L (.op f v (.new (r.ren Ren.swap))) R ε') :
    AgreeReg (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R :=
  AgreeReg.proof_newCommOp hE hI hW1 hl hr

/-- new-commute, for `inhale` -/
theorem AgreeReg.newCommInhale {L : LTyR I♭ Γ l} {A : S.Ty} {P : Assn I♭ (A :: Γ)}
    {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidReg .part L (.new (.inhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidReg .part L (.inhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeReg (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R :=
  AgreeReg.proof_newCommInhale hE hI hW1 hl hr

/-- new-commute, for `exhale` -/
theorem AgreeReg.newCommExhale {L : LTyR I♭ Γ l} {A : S.Ty} {P : Assn I♭ (A :: Γ)}
    {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidReg .part L (.new (.exhale A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidReg .part L (.exhale A P (.new (r.ren Ren.swap))) R ε') :
    AgreeReg (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R :=
  AgreeReg.proof_newCommExhale hE hI hW1 hl hr

/-- new-commute, for `observe` -/
theorem AgreeReg.newCommObserve {L : LTyR I♭ Γ l} {A : S.Ty} {P : Assn I♭ (A :: Γ)}
    {R : Assn I♭ Γ} {ε ε' : Fx} {r : RTm I♭ (A :: .base I.loc :: Γ) l .reg}
    (hl : ValidReg .part L (.new (.observe A (P.ren Ren.wk.lift) r)) R ε)
    (hr : ValidReg .part L (.observe A P (.new (r.ren Ren.swap))) R ε') :
    AgreeReg (.new (.observe A (P.ren Ren.wk.lift) r)) (.observe A P (.new (r.ren Ren.swap))) R :=
  AgreeReg.proof_newCommObserve hE hI hW1 hl hr

/-- new-commute, for `new` -/
theorem AgreeReg.newCommNew {L : LTyR I♭ Γ l} {R : Assn I♭ Γ} {ε ε' : Fx}
    {r : RTm I♭ (.base I.loc :: .base I.loc :: Γ) l .reg}
    (hl : ValidReg .part L (.new (.new r)) R ε)
    (hr : ValidReg .part L (.new (.new (r.ren Ren.swap))) R ε') :
    AgreeReg (.new (.new r)) (.new (.new (r.ren Ren.swap))) R :=
  AgreeReg.proof_newCommNew hE hI hW1 hl hr

end

end Ref

end SSA.Designated
