module

import Silmaril.SSA.RunInvariance.Thms

/-! Exercises Neel Krishnaswami's actual pool triples and guarded `roInv` rule. -/

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

-- Any knowledge-sensitive post and stop clause survive. Heap equality at
-- segment exits lifts to equality of the entire part on runs.
example {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml X : Type u} [Nominal 𝔸 Fml]
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hv : Pool.ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn (fun _ => {y | y.2 = p.1}) D c p.1) :
    Pool.ValidRuns M sem (fun K => {y | y ∈ Post K ∧ y.2 = p}) Sp D c p := by
  have h := RunInvariance.validRuns_of_ends hv he (fun _ _ _ => subset_rfl)
  exact h.conseq (fun _ _ h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩) fun _ => subset_rfl

namespace Guarded.Ref

open _root_.SSA.Guarded.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}

example (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es :=
  RunInvariance.scRuns_roInv hW

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hG : EffGens Es Sg 𝓔)
  (h : CDerOn Sg 𝓔 Ax (fun _ => SSA.Ref.CRuleD16.NoEqEffect) (.reg .part L r P ε))
  (hro : 𝓔.pred .ro ε)

include hE hI hW hL hS hG h hro

-- Actually extend the derivation by roInv. Both assertions are unrestricted.
example (F' F : CAssn T Γ) (δ : 𝓔.E Γ) :
    (scRuns T).ValidReg (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) :=
  (RunInvariance.reg_validRuns hE hI hW hL hS hG (fun a => a.1 rfl) (fun a => a.2 rfl)
    (CDerOn.roInv (by constructor <;> intro e <;> cases e) .part h hro F' F δ)).1

-- Inspect the original typed region's runs. The full entry holding,
-- including the obligation token, satisfies the actual exit assertion.
example {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hp : q ∈ P.sat γ) {D : Finset 𝔸}
    (hγ : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = q.1 ∧ q ∈ L.at γ y.1 ∧ (L.fx y.1).ro})
      (fun _ => ∅) D (r.den γ) q.1 := by
  obtain ⟨hv, he⟩ := RunInvariance.reg_validRuns hE hI hW hL hS hG
    (fun a => a.1 rfl) (fun a => a.2 rfl) h
  have hrun := RunInvariance.validRuns_ro (scRuns_validReg.mp hv γ q hp D hγ hq)
    (he .ro hro γ q hp D hγ hq) hq
  exact hrun.conseq (fun _ _ h => h.2) fun _ => subset_rfl

end Guarded.Ref
end SSA
