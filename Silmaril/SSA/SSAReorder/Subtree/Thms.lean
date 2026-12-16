module

public import Silmaril.SSA.SSAReorder.Subtree.Defs
import Silmaril.Proofs.SSA.SSAReorder.Subtree.Agreement

/-! Syntactic agreement of subtrees in Neel Krishnaswami’s (H3). -/

public section

namespace SSA.Ord

open Flow Iface

variable {S : Sig} {Γ L : Ctx S}

theorem SiblingPerm.eqv {r s : Rgn S Γ L} (h : SiblingPerm r s) : Rgn.Eqv r s :=
  Proofs.SiblingPerm.eqv h

variable {P : Iface S Γ L} {keep : Lab P.N → Prop} (G : Prog P)
  {par par' : P.KLab keep → Option (P.KLab keep)}
  {Γs Ks Γs' Ks' Γ₀ K₀ : Ctx S}
  {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
  {ν' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {μ' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A}
  {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A} {μ₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A}
  {n : Option (P.KLab keep)}

/-- (H3) A common subtree gives the same instructions and terminators
up to recursive sibling permutations in any common good scope. -/
theorem Iface.Der.rr_siblingPerm (hr : Rooted par')
    (d : P.Der keep par Γs ν Ks μ n) (d' : P.Der keep par' Γs' ν' Ks' μ' n)
    (ha : ∀ m, Anc par' n m → ∀ x, par x = m ↔ par' x = m)
    (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀) (l : Ren Ks K₀) (l' : Ren Ks' K₀)
    (hs : NP ν ν₀ σ) (hs' : NP ν' ν₀ σ') (hl : NP μ μ₀ l) (hl' : NP μ' μ₀ l')
    (hg : Good par' n ν₀ μ₀) : SiblingPerm (d.rr G σ l) (d'.rr G σ' l') :=
  Proofs.Iface.Der.rr_siblingPerm G hr d d' ha σ σ' l l' hs hs' hl hl' hg

/-- For complete derivations over the same tree the common context is the
program's own pair of input and exit contexts. -/
theorem Iface.Der.reg_siblingPerm (hr : Rooted par)
    (d d' : P.Der keep par Γ P.inpName L P.exitName none) :
    SiblingPerm (d.reg G) (d'.reg G) :=
  Proofs.Iface.Der.reg_siblingPerm G hr d d'

end SSA.Ord
