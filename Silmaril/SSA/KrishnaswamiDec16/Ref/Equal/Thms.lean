module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Equal.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Equal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Equal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

variable {l k k' : S.LTy}

theorem AgreeLabD16.pair {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t t' : RTmD16 I Γ l (.lab k)}
    {s s' : RTmD16 I Γ l (.lab k')} (ht : AgreeLabD16 t t' M₁) (hs : AgreeLabD16 s s' M₂) :
    AgreeLabD16 (.pair t s) (.pair t' s') (.prod M₁ M₂) :=
  AgreeLabD16.proof_pair ht hs

theorem AgreeLabD16.lam {A : S.Ty} {P : AssnD16 I (A :: Γ)} {φ : Fx} {r r' : RTmD16 I (A :: Γ) l .reg}
    (h : AgreeRegD16 r r' P) : AgreeLabD16 (.lam r) (.lam r') (.arr A P φ) := fun γ a => h (γ, a)

theorem AgreeRegD16.app {A : S.Ty} {P : AssnD16 I (A :: Γ)} {φ : Fx}
    {t t' : RTmD16 I Γ l (.lab (.arr A))}
    {v v' : Tm S .pure Γ A} (h : AgreeLabD16 t t' (.arr A P φ)) (hv : I.ValEq v v') :
    AgreeRegD16 (.app t v) (.app t' v') (P.subst v) :=
  AgreeRegD16.proof_app h hv

theorem AgreeRegD16.let_ {A : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ A}
    {r r' : RTmD16 I (A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeRegD16 r r' (P.wk.and (AssnD16.eqTop v))) :
    AgreeRegD16 (.let_ v r) (.let_ v' r') P :=
  AgreeRegD16.proof_let_ hv h

theorem AgreeRegD16.letpair {A B : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ (.prod A B)}
    {r r' : RTmD16 I (B :: A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeRegD16 r r' (P.wk.wk.and (AssnD16.pairTop v))) :
    AgreeRegD16 (.letpair v r) (.letpair v' r') P :=
  AgreeRegD16.proof_letpair hv h

theorem AgreeRegD16.case {A B : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : RTmD16 I (A :: Γ) l .reg} {r₂ r₂' : RTmD16 I (B :: Γ) l .reg} (hv : I.ValEq v v')
    (h₁ : AgreeRegD16 r₁ r₁' (P.wk.and (AssnD16.inlTop v)))
    (h₂ : AgreeRegD16 r₂ r₂' (P.wk.and (AssnD16.inrTop v))) :
    AgreeRegD16 (.case v r₁ r₂) (.case v' r₁' r₂') P :=
  AgreeRegD16.proof_case hv h₁ h₂

theorem AgreeRegD16.abort {P : AssnD16 I Γ} (v : Tm S .pure Γ .zero) (r r' : RTmD16 I Γ l .reg) :
    AgreeRegD16 r r' P := fun γ => (I.val v γ).elim

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-! ### Congruence: composition and iteration -/

theorem AgreeLabD16.slet {M : LTyRD16 I Γ k} {K : LTyRD16 I Γ k'}
    {t t' : RTmD16 I Γ l (.lab k)} {s s' : RTmD16 I Γ k (.lab k')} (hs : TypLabD16 M s K)
    (htt : AgreeLabD16 t t' M) (hss : AgreeLabD16 s s' K) :
    AgreeLabD16 (.slet t s) (.slet t' s') K :=
  AgreeLabD16.proof_slet hE hI hW1 hs htt hss

theorem AgreeRegD16.slet {M : LTyRD16 I Γ k} {P : AssnD16 I Γ}
    {t t' : RTmD16 I Γ l (.lab k)} {r r' : RTmD16 I Γ k .reg} (hr : TypRegD16 M r P)
    (htt : AgreeLabD16 t t' M) (hrr : AgreeRegD16 r r' P) :
    AgreeRegD16 (.slet t r) (.slet t' r') P :=
  AgreeRegD16.proof_slet hE hI hW1 hr htt hrr

theorem AgreeLabD16.fix {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'}
    {s s' : RTmD16 I Γ l (.lab k)} {t t' : RTmD16 I Γ (.prod k k') (.lab k')}
    (ht : TypLabD16 (.prod K M) t M) (hss : AgreeLabD16 s s' K) (htt : AgreeLabD16 t t' M) :
    AgreeLabD16 (.fix s t) (.fix s' t') M :=
  AgreeLabD16.proof_fix hE hI hW1 ht hss htt

/-! ### Congruence: the formers that take a step -/

omit hE hI hW1 in
theorem funSupports_contD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] (r : RTmD16 I (A :: Γ) l .reg)
    (γ : I.env Γ) (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => r.den (γ, j x) :=
  proof_funSupports_contD16 r γ j hj

/-- A step followed by continuations that agree at its postcondition. -/
theorem agree_stepD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {r r' : RTmD16 I (A :: Γ) l .reg} {P' : AssnD16 I (A :: Γ)} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hT : I.M.Triple c Pre {q | q.2 ∈ P'.sat (γ, j q.1)}) (hr : AgreeRegD16 r r' P') :
    I.M.Agree (Tree.bind c fun x => r.den (γ, j x)) (Tree.bind c fun x => r'.den (γ, j x))
      Pre :=
  proof_agree_stepD16 hE hI hW1 γ j hj hc hT hr

theorem AgreeRegD16.inhale {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r r' : RTmD16 I (A :: Γ) l .reg} (hr : AgreeRegD16 r r' (P.star F.wk)) :
    AgreeRegD16 (.inhale A P r) (.inhale A P r') F := fun γ =>
  agree_stepD16 hE hI hW1 (P' := P.star F.wk) γ id (fun _ _ => rfl) (supports_inhaleD16 P γ)
    (triple_inhale (M₀ := I.mach) hW1 (P.fam γ) (F.supports γ)) hr

theorem AgreeRegD16.exhale {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r r' : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : AgreeRegD16 r r' (F.wk.and (AssnD16.eqTop e))) :
    AgreeRegD16 (.exhale A P r) (.exhale A P r') ((P.subst e).star F) :=
  AgreeRegD16.proof_exhale hE hI hW1 e hdet hr

theorem AgreeRegD16.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r r' : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : AgreeRegD16 r r' (((P.subst e).star F).wk.and (AssnD16.eqTop e))) :
    AgreeRegD16 (.observe A P r) (.observe A P r') ((P.subst e).star F) :=
  AgreeRegD16.proof_observe hE hI hW1 e hfun hr

omit hI hW1 in
/-- The triple of `new`, with the hypothesis that the name is not in the context. -/
theorem triple_new_freshD16 (P : AssnD16 I Γ) (γ : I.env Γ) :
    I.M.Triple I.new (P.sat γ)
      {q | q.2 ∈ (P.wk.and (AssnD16.fresh (A := .base I.loc))).sat (γ, I.ofName q.1)} :=
  proof_triple_new_freshD16 hE P γ

theorem AgreeRegD16.new {P : AssnD16 I Γ} {r r' : RTmD16 I (.base I.loc :: Γ) l .reg}
    (hr : AgreeRegD16 r r' (P.wk.and AssnD16.fresh)) : AgreeRegD16 (.new r) (.new r') P :=
  AgreeRegD16.proof_new hE hI hW1 hr

theorem AgreeRegD16.op {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr)
    {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ sp.G) {F : AssnD16 I Γ}
    {r r' : RTmD16 I (S.etrg f :: Γ) l .reg} (hv : I.ValEq v v')
    (hr : AgreeRegD16 r r' ((sp.postAt v e).star F.wk)) :
    AgreeRegD16 (.op f v r) (.op f v' r') ((sp.preAt v e).star F) :=
  AgreeRegD16.proof_op hE hI hW1 sp hsp e hv hr

end

end Ref

end SSA
