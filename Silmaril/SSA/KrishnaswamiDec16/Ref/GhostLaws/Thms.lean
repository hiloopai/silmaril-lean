module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostLaws.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.GhostLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem RTmD16.den_havoc (Q : AssnD16 I Γ) (r : RTmD16 I Γ l .reg) (γ : I.env Γ) :
    (RTmD16.havoc Q r).den γ = Tree.bind (I.havocT ((Q.wk (A := .unit)).fam γ)) fun _ => r.den γ :=
  RTmD16.proof_den_havoc Q r γ

theorem supports_havocTD16 (Q : AssnD16 I Γ) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.havocT ((Q.wk (A := .unit)).fam γ)) :=
  proof_supports_havocTD16 Q γ

theorem supports_ret_valD16 {A : S.Ty} (e : Tm S .pure Γ A) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.ret (I.val e γ) : I.T (I.ty A)) :=
  proof_supports_ret_valD16 e γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- observe: the witness is what the precondition says it is. -/
theorem AgreeRegD16.observeLaw {A : S.Ty} {P : AssnD16 I (A :: Γ)} {R : AssnD16 I Γ}
    (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((P.subst e).star .top)) (r : RTmD16 I (A :: Γ) l .reg) :
    AgreeRegD16 (.observe A P r) (r.subst₁ e) R :=
  AgreeRegD16.proof_observeLaw hE hI hW1 e hfun hR r

/-- exhale-weaken, at any sort. -/
theorem AgreeRegD16.exhaleWeaken {A : S.Ty} {P P' : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    (e : Tm S .pure Γ A) (hPP' : P.Entails P') (hdet : ∀ γ, (P'.fam γ).Determinate)
    (r : RTmD16 I (A :: Γ) l .reg) :
    AgreeRegD16 (.exhale A P' r) (.exhale A P r) ((P.subst e).star F) :=
  AgreeRegD16.proof_exhaleWeaken hE hI hW1 e hPP' hdet r

/-- exhale-inhale: a havoc of a strictly exact assertion changes nothing. -/
theorem AgreeRegD16.exhaleInhale {P F : AssnD16 I Γ} (hsex : ∀ γ, (P.sat γ).Subsingleton)
    (r : RTmD16 I Γ l .reg) : AgreeRegD16 (RTmD16.havoc P r) r (P.star F) :=
  AgreeRegD16.proof_exhaleInhale hE hI hW1 hsex r

/-- new-discard: a name that is not used was never generated. -/
theorem AgreeRegD16.newDiscard (r : RTmD16 I Γ l .reg) (P : AssnD16 I Γ) :
    AgreeRegD16 (.new r.wk) r P :=
  AgreeRegD16.proof_newDiscard hE hI hW1 r P

end

theorem RTmD16.den_exit {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTmD16.exit (I := I) v).den γ = Tree.ret (I.val v γ) := rfl

theorem supp_fam_subsetD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (P.fam γ) ⊆ supp γ :=
  proof_supp_fam_subsetD16 P γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- An `inhale` of a precise assertion and its `exhale` at once leave the state as it was. -/
theorem outIs_inhaleExhaleD16 (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) (γ : I.env Γ) (w : W)
    (hav : ∃ (a : I.ty A) (p : W), p ∈ P.sat (γ, a) ∧ ∃ wp, Join w p wp) :
    I.M.OutIs ((RTmD16.inhale A P (.exhale .unit P.wk (RTmD16.exit .unit)) :
      RTmD16 I Γ (.arr .unit) .reg).den γ) w {Res.mk ∅ ((PUnit.unit : I.ty .unit), w)} :=
  proof_outIs_inhaleExhaleD16 hE hI hW1 hW2 hprec γ w hav

/-- inhale-exhale: a part that appears and is removed at once was never there. -/
theorem AgreeRegD16.inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : AssnD16 I (A :: Γ)}
    {F : AssnD16 I Γ} (hav : P.Avail)
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTmD16 I Γ l .reg) :
    AgreeRegD16 (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  AgreeRegD16.proof_inhaleExhale hE hI hW1 hW2 hav hprec r

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- havoc-absorb: a havoc of a stronger assertion before a havoc is absorbed by it. -/
theorem AgreeRegD16.havocAbsorb (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyRD16 I Γ l} {Q Q' R : AssnD16 I Γ}
    {ε : Fx} (hQQ : Q'.Entails Q)
    (hprec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {r : RTmD16 I Γ l .reg}
    (hl : ValidRegD16 .part L (RTmD16.havoc Q' (RTmD16.havoc Q r)) R ε) :
    AgreeRegD16 (RTmD16.havoc Q' (RTmD16.havoc Q r)) (RTmD16.havoc Q r) R :=
  AgreeRegD16.proof_havocAbsorb hE hI hW1 hW2 hQQ hprec hl

/-- havoc-idem -/
theorem AgreeRegD16.havocIdem (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyRD16 I Γ l} {Q R : AssnD16 I Γ}
    {ε : Fx} (hprec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {r : RTmD16 I Γ l .reg}
    (hl : ValidRegD16 .part L (RTmD16.havoc Q (RTmD16.havoc Q r)) R ε) :
    AgreeRegD16 (RTmD16.havoc Q (RTmD16.havoc Q r)) (RTmD16.havoc Q r) R :=
  AgreeRegD16.havocAbsorb hE hI hW1 hW2 (fun _ _ h => h) hprec hl

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- new-inhale-exhale, for one name. -/
theorem AgreeRegD16.newInhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : AssnD16 I (A :: .base I.loc :: Γ)} {F : AssnD16 I Γ} (hav : P.AvailNu)
    (hprec : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTmD16 I Γ l .reg) :
    AgreeRegD16 (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  AgreeRegD16.proof_newInhaleExhale hE hI hW1 hW2 hav hprec r

omit hE hI hW1 in
theorem supp_ofName_subsetD16 (x : 𝔸) : supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x} :=
  proof_supp_ofName_subsetD16 x

/-- new-inhale: `new` is an inhale of nothing at a location.  Every location is a name. -/
theorem AgreeRegD16.newInhale (hsurj : Function.Surjective I.ofName)
    (r : RTmD16 I (.base I.loc :: Γ) l .reg) (P : AssnD16 I Γ) :
    AgreeRegD16 (.new r) (.inhale (.base I.loc) AssnD16.emp r) P :=
  AgreeRegD16.proof_newInhale hE hI hW1 hsurj r P

end

end Ref

end SSA
