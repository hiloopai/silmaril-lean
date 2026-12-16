module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Par.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Par

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Par.lean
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
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S}

/-- The postcondition of the two threads and the frame is the precondition of what
follows. -/
theorem par_post_sub {A B : S.Ty} {Q₁ : Assn I♭ (A :: Γ)} {Q₂ : Assn I♭ (B :: Γ)} {F : Assn I♭ Γ}
    {φ₁ φ₂ : Fx} (γ : I.env Γ) (p : I.ty A × I.ty B) :
    {h | (p, h) ∈ starPost (Machine.parPost 𝔸 ((LTyR.arr A Q₁ φ₁).post γ)
        ((LTyR.arr B Q₂ φ₂).post γ)) (F.sat γ)} ⊆
      ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk).sat
        (((γ, p.1), p.2) : I.env (B :: A :: Γ)) :=
  proof_par_post_sub γ p

/-- The rule `par` (lab-assertions-par.md 1.2), in the partial mode.  No predicate holds of
its effect, so the effects of the exits of the threads and of `L` are not looked at. -/
theorem ValidReg.par (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {l : S.LTy}
    {L : LTyR I♭ Γ l} {A B : S.Ty} {Q₁ : Assn I♭ (A :: Γ)} {Q₂ : Assn I♭ (B :: Γ)}
    {P₁ P₂ F : Assn I♭ Γ} {r₁ : RTm I♭ Γ (.arr A) .reg} {r₂ : RTm I♭ Γ (.arr B) .reg}
    {r : RTm I♭ (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {ε₁ ε₂ ε φ₁ φ₂ : Fx}
    (h₁ : ValidReg m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁) (h₂ : ValidReg m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂)
    (t₁ : r₁.Thr) (t₂ : r₂.Thr)
    (h : ValidReg m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidReg .part L (.par r₁ r₂ r) ((P₁.star P₂).star F) Fx.none :=
  ValidReg.proof_par hE hW1 h₁ h₂ t₁ t₂ h

/-- A `par` of threads, followed by a thread, is a thread. -/
theorem RTm.thr_par {l : S.LTy} {A B : S.Ty} {r₁ : RTm I♭ Γ (.arr A) .reg}
    {r₂ : RTm I♭ Γ (.arr B) .reg} {r : RTm I♭ (B :: A :: Γ) l .reg} (t₁ : r₁.Thr) (t₂ : r₂.Thr)
    (t : r.Thr) : (RTm.par r₁ r₂ r).Thr := fun γ =>
  (Machine.Acts.inter I.sch (Or.inr rfl) (t₁ γ) (t₂ γ)).bind fun p => t ((γ, p.1), p.2)

/-- The actions of the tree of a term with `Wf`, in a model whose actions are local. -/
theorem RTm.acts_den (hL : ∀ a, I.mach.LocalAct a) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : RTm I♭ Γ l P) → t.Wf → (γ : I.env Γ) → SemActs I l P (t.den γ) :=
  @RTm.proof_acts_den 𝔸 _ _ S 𝒟 W _ I hL

/-- In a model whose actions are local ((I9)), a region with `Wf` is a thread. -/
theorem RTm.Wf.thr (hL : ∀ a, I.mach.LocalAct a) {l : S.LTy} {r : RTm I♭ Γ l .reg}
    (h : r.Wf) : r.Thr := fun γ => RTm.acts_den hL r h γ

end Ref

end SSA.Designated
