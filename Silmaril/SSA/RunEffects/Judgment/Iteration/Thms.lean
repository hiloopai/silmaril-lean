module

public import Silmaril.SSA.RunEffects.Judgment.Iteration.Defs
public import Silmaril.SSA.RunEffects.Judgment.Sequence.Thms

import Silmaril.Proofs.SSA.RunEffects.Judgment.Iteration

/-! Neel Krishnaswami, *ssa-v2*, §7.9, step 5. Silmaril proofs for the
two feedback rules. Rank hiding adapts SC/Conc/EffEx. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

variable {j : S.LTy} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ (.prod k j) (.lab j)} {s : CTm T Γ ξ l (.lab k)}
  {π : Pred} {γ : I.env Γ} {e : I.lab j} {q : LPart A W T.Fml} {D : Finset A}

/-- Every finite exit of the loop satisfies the assertion and the tag.
This conclusion requires no law for iteration of tree predicates. -/
theorem exits_dagger (body : Reserved.Lab .part (.prod K N) t N)
    (env : supp γ ⊆ D) (hx : supp e ⊆ D) (hp : supp q.1 ⊆ D)
    (mem : (e,q.1) ∈ Fx.restr (postD N γ q.2) N.fx π) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Fx.restr (postD K γ q.2) K.fx π) (fun _ => ∅)
      D (Tree.dagger (t.den γ) e) q.1 :=
  Proofs.exits_dagger he hi hw hl body env hx hp mem

/-- Feedback at one predicate and entry. -/
theorem fixAt (seq : Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : Iterates T π (t.den γ)) (exit : Reserved.CEffLab L s K)
    (body : Reserved.Lab .part (.prod K N) t N) (tag : (N.fx e).has π)
    (a : q ∈ N.at γ e) (hd : supp γ ∪ supp e ⊆ D) (hp : supp q.1 ⊆ D) :
    Reserved.EffAtR π L D ((s.fix t).den γ e) q :=
  Proofs.fixAt he hi hw hl seq iter exit body tag a hd hp

theorem fix (seq : ∀ π γ e, (N.fx e).has π → Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : ∀ π γ e, (N.fx e).has π → Iterates T π (t.den γ))
    (exit : Reserved.Lab .part L s K) (body : Reserved.Lab .part (.prod K N) t N) :
    Reserved.Lab .part L (.fix s t) N :=
  Proofs.fix he hi hw hl seq iter exit body

/-- The effect half of total feedback uses the existential invariant.
Well-foundedness is needed separately for total safety. -/
theorem fixTotal {O : S.Ty} {M : LTyR T.parts (O :: Γ) j}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (σ : FinPerm A) m n, ρ m n → ρ (σ • m) (σ • n))
    (seq : ∀ π γ e, (M.ex.fx e).has π → Binds T π (Tree.dagger (t.den γ) e) (s.den γ))
    (iter : ∀ π γ e, (M.ex.fx e).has π → Iterates T π (t.den γ))
    (exit : Reserved.Lab .part L s K) (body : Reserved.Lab .part (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    Reserved.Lab .part L (.fix s t) M.ex :=
  Proofs.fixTotal he hi hw hl ρ hρ seq iter exit body

end SSA.RunEffects.Judgment
