module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Equal.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Equal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Equal.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S}

variable {l k k' : S.LTy}

theorem AgreeLab.pair {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t t' : RTm I♭ Γ l (.lab k)}
    {s s' : RTm I♭ Γ l (.lab k')} (ht : AgreeLab t t' M₁) (hs : AgreeLab s s' M₂) :
    AgreeLab (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  AgreeLab.proof_pair ht hs

theorem AgreeLab.lam {A : S.Ty} {P : Assn I♭ (A :: Γ)} {φ : Fx} {r r' : RTm I♭ (A :: Γ) l .reg}
    (h : AgreeReg r r' P) : AgreeLab (.lam r) (.lam r') (.arr A P φ) := fun γ a => h (γ, a)

theorem AgreeReg.app {A : S.Ty} {P : Assn I♭ (A :: Γ)} {φ : Fx}
    {t t' : RTm I♭ Γ l (.lab (.arr A))}
    {v v' : Tm S .pure Γ A} (h : AgreeLab t t' (.arr A P φ)) (hv : I.ValEq v v') :
    AgreeReg (.app t v) (.app t' v') (P.subst v) :=
  AgreeReg.proof_app h hv

theorem AgreeReg.let_ {A : S.Ty} {P : Assn I♭ Γ} {v v' : Tm S .pure Γ A}
    {r r' : RTm I♭ (A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeReg r r' (P.wk.and (Assn.eqTop v))) :
    AgreeReg (.let_ v r) (.let_ v' r') P :=
  AgreeReg.proof_let_ hv h

theorem AgreeReg.letpair {A B : S.Ty} {P : Assn I♭ Γ} {v v' : Tm S .pure Γ (.prod A B)}
    {r r' : RTm I♭ (B :: A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeReg r r' (P.wk.wk.and (Assn.pairTop v))) :
    AgreeReg (.letpair v r) (.letpair v' r') P :=
  AgreeReg.proof_letpair hv h

theorem AgreeReg.case {A B : S.Ty} {P : Assn I♭ Γ} {v v' : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : RTm I♭ (A :: Γ) l .reg} {r₂ r₂' : RTm I♭ (B :: Γ) l .reg} (hv : I.ValEq v v')
    (h₁ : AgreeReg r₁ r₁' (P.wk.and (Assn.inlTop v)))
    (h₂ : AgreeReg r₂ r₂' (P.wk.and (Assn.inrTop v))) :
    AgreeReg (.case v r₁ r₂) (.case v' r₁' r₂') P :=
  AgreeReg.proof_case hv h₁ h₂

theorem AgreeReg.abort {P : Assn I♭ Γ} (v : Tm S .pure Γ .zero) (r r' : RTm I♭ Γ l .reg) :
    AgreeReg r r' P := fun γ => (I.val v γ).elim

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-! ### Congruence: composition and iteration -/

theorem AgreeLab.slet {M : LTyR I♭ Γ k} {K : LTyR I♭ Γ k'}
    {t t' : RTm I♭ Γ l (.lab k)} {s s' : RTm I♭ Γ k (.lab k')} (hs : TypLab M s K)
    (htt : AgreeLab t t' M) (hss : AgreeLab s s' K) :
    AgreeLab (.slet t s) (.slet t' s') K :=
  AgreeLab.proof_slet hE hI hW1 hs htt hss

theorem AgreeReg.slet {M : LTyR I♭ Γ k} {P : Assn I♭ Γ}
    {t t' : RTm I♭ Γ l (.lab k)} {r r' : RTm I♭ Γ k .reg} (hr : TypReg M r P)
    (htt : AgreeLab t t' M) (hrr : AgreeReg r r' P) :
    AgreeReg (.slet t r) (.slet t' r') P :=
  AgreeReg.proof_slet hE hI hW1 hr htt hrr

theorem AgreeLab.fix {K : LTyR I♭ Γ k} {M : LTyR I♭ Γ k'}
    {s s' : RTm I♭ Γ l (.lab k)} {t t' : RTm I♭ Γ (.prod k k') (.lab k')}
    (ht : TypLab (.prod K M) t M) (hss : AgreeLab s s' K) (htt : AgreeLab t t' M) :
    AgreeLab (.fix s t) (.fix s' t') M :=
  AgreeLab.proof_fix hE hI hW1 ht hss htt

/-! ### Congruence: the formers that take a step -/

omit hE hI hW1 in
theorem funSupports_cont {A : S.Ty} {X : Type} [Nominal 𝔸 X] (r : RTm I♭ (A :: Γ) l .reg)
    (γ : I.env Γ) (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => r.den (γ, j x) :=
  proof_funSupports_cont r γ j hj

/-- A step followed by continuations that agree at its postcondition. -/
theorem agree_step {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {r r' : RTm I♭ (A :: Γ) l .reg} {P' : Assn I♭ (A :: Γ)} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hT : I.M.Triple c Pre {q | q.2 ∈ P'.sat (γ, j q.1)}) (hr : AgreeReg r r' P') :
    I.M.Agree (Tree.bind c fun x => r.den (γ, j x)) (Tree.bind c fun x => r'.den (γ, j x))
      Pre :=
  proof_agree_step hE hI hW1 γ j hj hc hT hr

theorem AgreeReg.inhale {A : S.Ty} {P : Assn I♭ (A :: Γ)} {F : Assn I♭ Γ}
    {r r' : RTm I♭ (A :: Γ) l .reg} (hr : AgreeReg r r' (P.star F.wk)) :
    AgreeReg (.inhale A P r) (.inhale A P r') F := fun γ =>
  agree_step hE hI hW1 (P' := P.star F.wk) γ id (fun _ _ => rfl) (supports_inhale P γ)
    (triple_inhale (M₀ := I.mach) hW1 (P.fam γ) (F.supports γ)) hr

theorem AgreeReg.exhale {A : S.Ty} {P : Assn I♭ (A :: Γ)} {F : Assn I♭ Γ}
    {r r' : RTm I♭ (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : AgreeReg r r' (F.wk.and (Assn.eqTop e))) :
    AgreeReg (.exhale A P r) (.exhale A P r') ((P.subst e).star F) :=
  AgreeReg.proof_exhale hE hI hW1 e hdet hr

theorem AgreeReg.observe {A : S.Ty} {P : Assn I♭ (A :: Γ)} {F : Assn I♭ Γ}
    {r r' : RTm I♭ (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : AgreeReg r r' (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    AgreeReg (.observe A P r) (.observe A P r') ((P.subst e).star F) :=
  AgreeReg.proof_observe hE hI hW1 e hfun hr

omit hI hW1 in
/-- The triple of `new`, with the hypothesis that the name is not in the context. -/
theorem triple_new_fresh (P : Assn I♭ Γ) (γ : I.env Γ) :
    I.M.Triple I.new (P.sat γ)
      {q | q.2 ∈ (P.wk.and (Assn.fresh (A := .base I.loc))).sat (γ, I.ofName q.1)} :=
  proof_triple_new_fresh hE P γ

theorem AgreeReg.new {P : Assn I♭ Γ} {r r' : RTm I♭ (.base I.loc :: Γ) l .reg}
    (hr : AgreeReg r r' (P.wk.and Assn.fresh)) : AgreeReg (.new r) (.new r') P :=
  AgreeReg.proof_new hE hI hW1 hr

theorem AgreeReg.op {f : S.EOp} (sp : Spec I♭ f) {fr : Prop} (hsp : sp.Valid fr)
    {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ sp.G) {F : Assn I♭ Γ}
    {r r' : RTm I♭ (S.etrg f :: Γ) l .reg} (hv : I.ValEq v v')
    (hr : AgreeReg r r' ((sp.postAt v e).star F.wk)) :
    AgreeReg (.op f v r) (.op f v' r') ((sp.preAt v e).star F) :=
  AgreeReg.proof_op hE hI hW1 sp hsp e hv hr

end

end Ref

end SSA.Designated
