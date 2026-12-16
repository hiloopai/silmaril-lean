module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Replace.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Replace

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Replace.lean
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
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

/-- A location whose names avoid `D` is a name outside `D`, when every location is a name. -/
theorem exists_name (hsurj : Function.Surjective I.ofName) (y : I.ty (.base I.loc))
    (D : Finset 𝔸) (hy : Disjoint (supp (𝔸 := 𝔸) y) D) : ∃ x : 𝔸, I.ofName x = y ∧ x ∉ D :=
  proof_exists_name hsurj y D hy

namespace NoChoice

variable {A B : S.Ty} {Q : Assn I♭ (A :: B :: Γ)}

theorem eq (h : NoChoice Q) {δ : I.env (B :: Γ)} {a a' : I.ty A} {q q' : W}
    (hq : q ∈ Q.sat (δ, a)) (hq' : q' ∈ Q.sat (δ, a')) : a = a' ∧ q = q' :=
  proof_eq h hq hq'

/-- The heap and the witness have only the names of the family. -/
theorem supp_subset_fam (h : NoChoice Q) {δ : I.env (B :: Γ)} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (δ, a)) : supp (𝔸 := 𝔸) (a, q) ⊆ supp (Q.fam δ) :=
  proof_supp_subset_fam h hq

end NoChoice

section Spec

variable {A : S.Ty} {Q : Assn I♭ (A :: .base I.loc :: Γ)}

theorem NoChoice.supp_le (h : NoChoice Q) {γ : I.env Γ} {y : 𝔸} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) :
    supp (𝔸 := 𝔸) (a, q) ⊆ supp γ ∪ {y} :=
  NoChoice.proof_supp_le h hq

theorem NoChoice.supp_out_le (hW1 : NomSepAlg.W1 𝔸 W) (h : NoChoice Q) {γ : I.env Γ} {y : 𝔸}
    {a : I.ty A} {q v wq : W}
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) (hj : Join v q wq) :
    supp (𝔸 := 𝔸) (a, wq) ⊆ supp γ ∪ {y} ∪ supp v :=
  NoChoice.proof_supp_out_le hW1 h hq hj

/-- The bound names of the `inhale` are none. -/
theorem NoChoice.sdiff_eq (h : NoChoice Q) {δ : I.env (.base I.loc :: Γ)} {a : I.ty A} {q : W}
    (hq : q ∈ Q.sat (δ, a)) : supp (𝔸 := 𝔸) (a, q) \ supp (Q.fam δ) = ∅ :=
  NoChoice.proof_sdiff_eq h hq

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hE hI in
theorem specOut_canon (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {o : Res 𝔸 (I.ty A × W)}
    (ho : o ∈ specOut Q γ v) : ∃ (y : 𝔸) (a : I.ty A) (q wq : W), y ∉ supp (𝔸 := 𝔸) γ ∧
      y ∉ supp (𝔸 := 𝔸) v ∧ q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ)) ∧
      Join v q wq ∧ o = Res.mk {y} (a, wq) :=
  proof_specOut_canon hW1 hnc ho

omit hE hI hW1 in
theorem specOut_intro (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {y : 𝔸} {a : I.ty A} {q wq : W}
    (hyγ : y ∉ supp (𝔸 := 𝔸) γ) (hyv : y ∉ supp (𝔸 := 𝔸) v)
    (hq : q ∈ Q.sat (((γ, I.ofName y), a) : I.env (A :: .base I.loc :: Γ))) (hj : Join v q wq) :
    Res.mk {y} (a, wq) ∈ specOut Q γ v :=
  proof_specOut_intro hnc hyγ hyv hq hj

omit hE hI in
/-- Two outcomes at two new names are one outcome. -/
theorem spec_unique (hnc : NoChoice Q) {γ : I.env Γ} {v : W} {y₁ y₂ : 𝔸} {a₁ a₂ : I.ty A}
    {q₁ q₂ wq₁ wq₂ : W} (h₁γ : y₁ ∉ supp (𝔸 := 𝔸) γ) (h₁v : y₁ ∉ supp (𝔸 := 𝔸) v)
    (h₂γ : y₂ ∉ supp (𝔸 := 𝔸) γ) (h₂v : y₂ ∉ supp (𝔸 := 𝔸) v)
    (hq₁ : q₁ ∈ Q.sat (((γ, I.ofName y₁), a₁) : I.env (A :: .base I.loc :: Γ)))
    (hj₁ : Join v q₁ wq₁)
    (hq₂ : q₂ ∈ Q.sat (((γ, I.ofName y₂), a₂) : I.env (A :: .base I.loc :: Γ)))
    (hj₂ : Join v q₂ wq₂) :
    (Res.mk {y₁} (a₁, wq₁) : Res 𝔸 (I.ty A × W)) = Res.mk {y₂} (a₂, wq₂) :=
  proof_spec_unique hW1 hnc h₁γ h₁v h₂γ h₂v hq₁ hj₁ hq₂ hj₂

end

end Spec

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- The specification statement has the outcomes `specOut`, from a state with a part in `P`. -/
theorem outIs_specTm {A : S.Ty} {P : Assn I♭ Γ} {Q : Assn I♭ (A :: .base I.loc :: Γ)}
    (hP : ∀ γ, (P.sat γ).Subsingleton) (γ : I.env Γ) {p₀ fg w : W} (hp : p₀ ∈ P.sat γ)
    (hjw : Join p₀ fg w) : I.M.OutIs ((RTm.specTm P Q).den γ) w (specOut Q γ fg) :=
  proof_outIs_specTm hE hI hW1 hP γ hp hjw

/-- replace, for one new name. -/
theorem AgreeReg.replace (hsurj : Function.Surjective I.ofName) {A : S.Ty} {P F : Assn I♭ Γ}
    {Q : Assn I♭ (A :: .base I.loc :: Γ)} {c : RTm I♭ Γ (.arr A) .reg} {ε φ : Fx}
    (hc : ValidReg .tot (.arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) φ) c P ε)
    (hnb : ε.nb) (hP : ∀ γ, (P.sat γ).Subsingleton) (hnc : NoChoice Q)
    (r : RTm I♭ (A :: Γ) l .reg) :
    AgreeReg (.slet (.lam r) c)
      (.exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
        ((r.ren Ren.wk.lift).ren Ren.wk.lift)))) (P.star F) :=
  AgreeReg.proof_replace hE hI hW1 hsurj hc hnb hP hnc r

end

end Ref

end SSA.Designated
