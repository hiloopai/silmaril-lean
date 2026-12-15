module

public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.GhostLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

theorem RTm.den_havoc (Q : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (RTm.havoc Q r).den γ = Tree.bind (I.havocT ((Q.wk (A := .unit)).fam γ)) fun _ => r.den γ :=
  RTm.proof_den_havoc Q r γ

theorem supports_havocT (Q : Assn I Γ) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.havocT ((Q.wk (A := .unit)).fam γ)) :=
  proof_supports_havocT Q γ

theorem supports_ret_val {A : S.Ty} (e : Tm S .pure Γ A) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.ret (I.val e γ) : I.T (I.ty A)) :=
  proof_supports_ret_val e γ

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- observe: the witness is what the precondition says it is. -/
theorem AgreeReg.observeLaw {A : S.Ty} {P : Assn I (A :: Γ)} {R : Assn I Γ}
    (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((P.subst e).star .top)) (r : RTm I (A :: Γ) l .reg) :
    AgreeReg (.observe A P r) (r.subst₁ e) R :=
  AgreeReg.proof_observeLaw hE hI hW1 e hfun hR r

/-- exhale-weaken, at any sort. -/
theorem AgreeReg.exhaleWeaken {A : S.Ty} {P P' : Assn I (A :: Γ)} {F : Assn I Γ}
    (e : Tm S .pure Γ A) (hPP' : P.Entails P') (hdet : ∀ γ, (P'.fam γ).Determinate)
    (r : RTm I (A :: Γ) l .reg) :
    AgreeReg (.exhale A P' r) (.exhale A P r) ((P.subst e).star F) :=
  AgreeReg.proof_exhaleWeaken hE hI hW1 e hPP' hdet r

/-- exhale-inhale: a havoc of a strictly exact assertion changes nothing. -/
theorem AgreeReg.exhaleInhale {P F : Assn I Γ} (hsex : ∀ γ, (P.sat γ).Subsingleton)
    (r : RTm I Γ l .reg) : AgreeReg (RTm.havoc P r) r (P.star F) :=
  AgreeReg.proof_exhaleInhale hE hI hW1 hsex r

/-- new-discard: a name that is not used was never generated. -/
theorem AgreeReg.newDiscard (r : RTm I Γ l .reg) (P : Assn I Γ) :
    AgreeReg (.new r.wk) r P :=
  AgreeReg.proof_newDiscard hE hI hW1 r P

end

theorem RTm.den_exit {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (RTm.exit (I := I) v).den γ = Tree.ret (I.val v γ) := rfl

theorem supp_fam_subset {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (P.fam γ) ⊆ supp γ :=
  proof_supp_fam_subset P γ

/-- A private set of names that avoids the state is not seen in an outcome at `()`. -/
theorem mk_unit_eq {w : W} {B : Finset 𝔸} (hB : Disjoint B (supp w)) :
    Res.mk B ((PUnit.unit : PUnit.{1}), w) = Res.mk ∅ ((PUnit.unit : PUnit.{1}), w) :=
  proof_mk_unit_eq hB

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- An `inhale` of a precise assertion and its `exhale` at once leave the state as it was. -/
theorem outIs_inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) (γ : I.env Γ) (w : W)
    (hav : ∃ (a : I.ty A) (p : W), p ∈ P.sat (γ, a) ∧ ∃ wp, Join w p wp) :
    I.M.OutIs ((RTm.inhale A P (.exhale .unit P.wk (RTm.exit .unit)) :
      RTm I Γ (.arr .unit) .reg).den γ) w {Res.mk ∅ ((PUnit.unit : I.ty .unit), w)} :=
  proof_outIs_inhaleExhale hE hI hW1 hW2 hprec γ w hav

/-- inhale-exhale: a part that appears and is removed at once was never there. -/
theorem AgreeReg.inhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    {F : Assn I Γ} (hav : P.Avail)
    (hprec : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTm I Γ l .reg) :
    AgreeReg (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F :=
  AgreeReg.proof_inhaleExhale hE hI hW1 hW2 hav hprec r

end

/-- Binding names that do not occur changes nothing. -/
theorem _root_.SSA.Nom.Res.nu_eq_of_disjoint {α : Type*} [Nominal 𝔸 α] {B : Finset 𝔸}
    {o : Res 𝔸 α} (h : Disjoint B (supp o)) : Res.nu B o = o :=
  _root_.SSA.Nom.Res.proof_nu_eq_of_disjoint h

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- havoc-absorb: a havoc of a stronger assertion before a havoc is absorbed by it. -/
theorem AgreeReg.havocAbsorb (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR I Γ l} {Q Q' R : Assn I Γ}
    {ε : Fx} (hQQ : Q'.Entails Q)
    (hprec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {r : RTm I Γ l .reg}
    (hl : ValidReg .part L (RTm.havoc Q' (RTm.havoc Q r)) R ε) :
    AgreeReg (RTm.havoc Q' (RTm.havoc Q r)) (RTm.havoc Q r) R :=
  AgreeReg.proof_havocAbsorb hE hI hW1 hW2 hQQ hprec hl

/-- havoc-idem -/
theorem AgreeReg.havocIdem (hW2 : NomSepAlg.W2 𝔸 W) {L : LTyR I Γ l} {Q R : Assn I Γ}
    {ε : Fx} (hprec : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {r : RTm I Γ l .reg}
    (hl : ValidReg .part L (RTm.havoc Q (RTm.havoc Q r)) R ε) :
    AgreeReg (RTm.havoc Q (RTm.havoc Q r)) (RTm.havoc Q r) R :=
  AgreeReg.havocAbsorb hE hI hW1 hW2 (fun _ _ h => h) hprec hl

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- new-inhale-exhale, for one name. -/
theorem AgreeReg.newInhaleExhale (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : Assn I Γ} (hav : P.AvailNu)
    (hprec : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate)
    (r : RTm I Γ l .reg) :
    AgreeReg (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F :=
  AgreeReg.proof_newInhaleExhale hE hI hW1 hW2 hav hprec r

omit hE hI hW1 in
theorem supp_ofName_subset (x : 𝔸) : supp (𝔸 := 𝔸) (I.ofName x) ⊆ {x} :=
  proof_supp_ofName_subset x

/-- new-inhale: `new` is an inhale of nothing at a location.  Every location is a name. -/
theorem AgreeReg.newInhale (hsurj : Function.Surjective I.ofName)
    (r : RTm I (.base I.loc :: Γ) l .reg) (P : Assn I Γ) :
    AgreeReg (.new r) (.inhale (.base I.loc) Assn.emp r) P :=
  AgreeReg.proof_newInhale hE hI hW1 hsurj r P

end

end Ref

end SSA
