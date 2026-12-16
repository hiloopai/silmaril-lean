module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-! ## What an equation says of the instance -/

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

/-- An equation holds of the instance if and only if, at each part of the precondition, knowing
the names of the environment and of the part, or more, the denotations of its two sides are equal
at the type, for the postcondition of the stoup with the names of the part known. -/
theorem ceqReg_ofTEq_iff9BA {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} :
    CEqReg9BA (EqSemD16.ofTEq T hE hI hW1) L r r' P ↔
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        I.Mt.TEqRev T.sem (Machine.namesPost (postDD16 L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ)
          q.1 :=
  ⟨fun h γ q hq D hD hqD => (h γ q hq D hD hqD).2.2,
    fun h γ q hq D hD hqD => ⟨monotone_namesPostD16 _, monotone_const, h γ q hq D hD hqD⟩⟩

end Laws

end Ref

end SSA
