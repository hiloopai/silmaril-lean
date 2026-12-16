module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Par.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Par

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Par.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

/-- The postcondition of the two threads and the frame is the precondition of what
follows. -/
theorem par_post_subD16 {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)} {Q₂ : AssnD16 I (B :: Γ)} {F : AssnD16 I Γ}
    {φ₁ φ₂ : Fx} (γ : I.env Γ) (p : I.ty A × I.ty B) :
    {h | (p, h) ∈ starPost (Machine.parPost 𝔸 ((LTyRD16.arr A Q₁ φ₁).post γ)
        ((LTyRD16.arr B Q₂ φ₂).post γ)) (F.sat γ)} ⊆
      ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk).sat
        (((γ, p.1), p.2) : I.env (B :: A :: Γ)) :=
  proof_par_post_subD16 γ p

/-- The rule `par` (lab-assertions-par.md 1.2), in the partial mode.  No predicate holds of
its effect, so the effects of the exits of the threads and of `L` are not looked at. -/
theorem ValidRegD16.par (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {l : S.LTy}
    {L : LTyRD16 I Γ l} {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)} {Q₂ : AssnD16 I (B :: Γ)}
    {P₁ P₂ F : AssnD16 I Γ} {r₁ : RTmD16 I Γ (.arr A) .reg} {r₂ : RTmD16 I Γ (.arr B) .reg}
    {r : RTmD16 I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {ε₁ ε₂ ε φ₁ φ₂ : Fx}
    (h₁ : ValidRegD16 m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁) (h₂ : ValidRegD16 m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂)
    (t₁ : r₁.Thr) (t₂ : r₂.Thr)
    (h : ValidRegD16 m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidRegD16 .part L (.par r₁ r₂ r) ((P₁.star P₂).star F) Fx.none :=
  ValidRegD16.proof_par hE hW1 h₁ h₂ t₁ t₂ h

/-- A `par` of threads, followed by a thread, is a thread. -/
theorem RTmD16.thr_par {l : S.LTy} {A B : S.Ty} {r₁ : RTmD16 I Γ (.arr A) .reg}
    {r₂ : RTmD16 I Γ (.arr B) .reg} {r : RTmD16 I (B :: A :: Γ) l .reg} (t₁ : r₁.Thr) (t₂ : r₂.Thr)
    (t : r.Thr) : (RTmD16.par r₁ r₂ r).Thr := fun γ =>
  (Machine.Acts.inter I.sch (Or.inr rfl) (t₁ γ) (t₂ γ)).bind fun p => t ((γ, p.1), p.2)

/-- The actions of the tree of a term with `Wf`, in a model whose actions are local. -/
theorem RTmD16.acts_den (hL : ∀ a, I.mach.LocalAct a) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : RTmD16 I Γ l P) → t.Wf → (γ : I.env Γ) → SemActsD16 I l P (t.den γ) :=
  @RTmD16.proof_acts_den 𝔸 _ _ S W _ I hL

/-- In a model whose actions are local ((I9)), a region with `Wf` is a thread. -/
theorem RTmD16.Wf.thr (hL : ∀ a, I.mach.LocalAct a) {l : S.LTy} {r : RTmD16 I Γ l .reg}
    (h : r.Wf) : r.Thr := fun γ => RTmD16.acts_den hL r h γ

end Ref

end SSA
