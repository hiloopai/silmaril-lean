module

public import Silmaril.SSA.RunJudgments.Iteration.Thms
public import Silmaril.SSA.RunCong.Iter.Thms

import Silmaril.Proofs.SSA.RunJudgments.ReadOnly

/-! Neel Krishnaswami, *ssa-v2*, §7.3 and §7.10 at `8534662a`.
Silmaril proof for read-only loops. The comparison body only needs to
agree on reentries at the original part using the original names. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

section Trees

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- A read-only loop needs bounds on the rounds at the original part and
reservation only. Reentry must stay in the invariant. -/
theorem ro_dagger [Nominal A X] [Nominal A Y]
    (hw : NomSepAlg.W1 A W) (hmach : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (σ : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → σ • r ∈ sem (σ • φ))
    {D : Finset A} {p : Part A W F} {x : X} {J : Set (X × Part A W F)}
    {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} (support : FunSupports (↑D : Set A) c)
    (round : ∀ z, supp z ⊆ D → (z,p) ∈ J →
      Pool.ValidRuns M sem (fun _ => sumPost Set.univ J) (fun _ => ∅) D (c z) p ∧
        Reserved.RoR M sem D (c z) p)
    (hx : supp x ⊆ D) (hm : (x,p) ∈ J) : Reserved.RoR M sem D (Tree.dagger c x) p :=
  Proofs.ro_dagger hw hmach he hi hs support round hx hm

end Trees

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- The SC laws discharge the tree premise of feedback at read-only. -/
theorem iter_ro : IterLaw T .ro :=
  Proofs.iter_ro he hi hw hl

variable {j : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ (.prod k j) (.lab j)} {s : CTm T Γ ξ l (.lab k)}

/-- At an entry promising read-only, any other promised tag propagates
through the loop without a determinacy or deadlock composition law. -/
theorem fixAt_ro (exit : Reserved.CEffLab L s K)
    (body : Reserved.Lab .part (.prod K N) t N)
    {π : Pred} {γ : I.env Γ} {e : I.lab j} {q : LPart A W T.Fml} {D : Finset A}
    (ro : (N.fx e).ro) (tag : (N.fx e).has π) (a : q ∈ N.at γ e)
    (hd : supp γ ∪ supp e ⊆ D) (hp : supp q.1 ⊆ D) :
    Reserved.EffAtR π L D ((s.fix t).den γ e) q :=
  Proofs.fixAt_ro he hi hw hl exit body ro tag a hd hp

/-- Entries promising no predicates need no read-only hypothesis. -/
theorem fix_ro (exit : Reserved.Lab .part L s K)
    (body : Reserved.Lab .part (.prod K N) t N)
    (ro : ∀ γ e, (N.at γ e).Nonempty → ∀ π, (N.fx e).has π → (N.fx e).ro) :
    Reserved.Lab .part L (.fix s t) N :=
  Proofs.fix_ro he hi hw hl exit body ro

end SSA.RunEffects.Judgment
