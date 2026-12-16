module

public import Silmaril.SSA.SSAReorder.Subtree.Defs

/-!
A syntactic strengthening of Neel Krishnaswami's argument in
`lean/SSA/Ord/RegRel.lean`. Keep the two permutations at each level of
the induction, before using any equation of the label calculus.
-/

public section

namespace SSA.Ord.Proofs

open Flow Iface

variable {S : Sig} {Γ L : Ctx S}

theorem SiblingPerm.eqv {r s : Rgn S Γ L} (h : SiblingPerm r s) : Rgn.Eqv r s := by
  induction h with
  | level b ρ π τ left _ κ κ' jump w w' _ ih =>
    exact (lvl_perm b ρ τ π left κ' κ jump w' w (fun _ y => (ih y).symm)).symm

variable {P : Iface S Γ L} {keep : Lab P.N → Prop} (G : Prog P)
  {par par' : P.KLab keep → Option (P.KLab keep)}
  {Γs Ks Γs' Ks' Γ₀ K₀ : Ctx S}
  {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
  {ν' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {μ' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A}
  {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A} {μ₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A}
  {n : Option (P.KLab keep)}

-- The two derivations can index the same child by propositionally equal labels.
private theorem child {A : S.Ty} {x y : Var P.N A} {hx : keep ⟨A, x⟩} {hy : keep ⟨A, y⟩}
    (h : x = y) (d' : P.Der keep par' Γs' ν' Ks' μ' (some ⟨⟨A, y⟩, hy⟩))
    (σ' : Ren Γs' Γ₀) (l' : Ren Ks' K₀) (r : Rgn S (A :: Γ₀) K₀)
    (ih : ∀ d : P.Der keep par' Γs' ν' Ks' μ' (some ⟨⟨A, x⟩, hx⟩),
      SiblingPerm r (d.rr G σ' l')) : SiblingPerm r (d'.rr G σ' l') := by
  subst y
  exact ih d'

/-- (H3) A common subtree gives the same instructions and terminators
up to recursive sibling permutations in any common good scope. -/
theorem Iface.Der.rr_siblingPerm (hr : Rooted par')
    (d : P.Der keep par Γs ν Ks μ n) (d' : P.Der keep par' Γs' ν' Ks' μ' n)
    (ha : ∀ m, Anc par' n m → ∀ x, par x = m ↔ par' x = m)
    (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀) (l : Ren Ks K₀) (l' : Ren Ks' K₀)
    (hs : NP ν ν₀ σ) (hs' : NP ν' ν₀ σ') (hl : NP μ μ₀ l) (hl' : NP μ' μ₀ l')
    (hg : Good par' n ν₀ μ₀) : SiblingPerm (d.rr G σ l) (d'.rr G σ' l') := by
  induction d generalizing Γs' Ks' Γ₀ K₀ with
  | @dom Γs ν Ks μ n C ch hk hp hi hu ρ hρ κ hκ sub ih =>
    cases d' with
    | dom _ C' ch' hk' hp' hi' hu' ρ' hρ' κ' hκ' sub' =>
      have e : Enum C ch {x | par' x = n} := by
        have eq : {x | par x = n} = {x | par' x = n} := Set.ext (ha n (.refl n))
        rw [← eq]
        exact Enum.of_dom hk hp hi hu
      have e' : Enum C' ch' {x | par' x = n} := Enum.of_dom hk' hp' hi' hu'
      obtain ⟨π, hπ⟩ := e.bij e'
      obtain ⟨τ, hτ⟩ := e'.bij e
      have ik := e'.inj_labName hg.2.1 (fun y hy => hg.2.2.2 y (hy ▸ sanc_par y))
      rw [Der.rr_dom, Der.rr_dom, NP.unique (NP.comp hρ hs) (NP.comp hρ' hs') hg.1]
      refine .level _ _ π τ (fun _ x => hi _ _ ((hτ _).trans (hπ x)))
        (fun _ y => hi' _ _ ((hπ _).trans (hτ y))) _ _ ?_ _ _ ?_
      · exact NP.unique (NP.comp hκ' (NP_appLift hl'))
          (NP.comp (NP.comp hκ (NP_appLift hl)) (NP_appMap _ hπ)) ik
      · intro A y
        erw [Der.rr_lren]
        have hx := (ha n (.refl n) _).mp (hp (τ y))
        have ha₁ : Anc par' n (some ⟨⟨A, ch (τ y)⟩, hk (τ y)⟩) := .step (hx ▸ .refl _)
        refine child G (hx := hk (τ y)) (hτ y) (sub' y) _ _ _ (fun d'' => ?_)
        exact ih (τ y) d'' (fun m hm => ha m (ha₁.trans hm))
          _ _ _ _ (NP_scope _ hs) (NP_scope _ hs') (NP.comp (NP_appLift hl) (NP_appMap _ hπ))
          (NP_appLift hl') (hg.child_dom hr hx e')

/-- For complete derivations over the same tree the common context is the
program's own pair of input and exit contexts. -/
theorem Iface.Der.reg_siblingPerm (hr : Rooted par)
    (d d' : P.Der keep par Γ P.inpName L P.exitName none) :
    SiblingPerm (d.reg G) (d'.reg G) := by
  rw [← d.rr_id G, ← d'.rr_id G]
  exact Iface.Der.rr_siblingPerm G hr d d' (fun _ _ _ => Iff.rfl) _ _ _ _
    (NP.id _) (NP.id _) (NP.id _) (NP.id _) (Good.root par)

end SSA.Ord.Proofs
