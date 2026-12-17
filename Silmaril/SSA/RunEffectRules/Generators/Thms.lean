module

public import Silmaril.SSA.RunEffectRules.Composition.Thms
public import Silmaril.SSA.RunEffects.SegmentBridge.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Generators

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §§7.3 and 7.10.
Silmaril proof using the standard segment rule on the generator alone. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {L : LTyR T.parts Γ l} {B : S.Ty} {P : CAssn T (B :: Γ)}
  {γ : I.env Γ} {q : LPart A W T.Fml} {D : Finset A} {π : Pred} {δ g : Fx}

theorem yield (Es : EffSem I) (P : CAssn T (B :: Γ)) :
    Designated.SC.CEffReg Es (LTyR.arr B P Fx.one).wk
      (CTm.retVar T Γ ξ B) P Fx.one :=
  Proofs.yield Es P

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl
variable (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

/-- Retain the actual intermediate assertion while converting the effect of
the generator alone. The continuation can use arbitrary thread nodes. -/
theorem step {ξ' : Comp (B :: Γ)} {c : T.Tr (I.ty B)} {r : CTm T (B :: Γ) ξ' l .reg}
    (seq : Binds T π c (fun x => r.den (γ, x)))
    (gen : EffAt (EffSem.std he hi hw hl) π (.arr B P Fx.one) γ D c q)
    (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (cont : Reserved.CEffReg L.wk r P δ) (tag : δ.has π) :
    Reserved.EffAtR π L D (Tree.bind c fun x => r.den (γ, x)) q :=
  Proofs.step he hi hw hl h0 seq gen env known cont tag

/-- Only a separate determinacy promise needs a bind law. The
read-only witness bounds the composite for every tree predicate. -/
theorem step_tag {ξ' : Comp (B :: Γ)} {c : T.Tr (I.ty B)} {r : CTm T (B :: Γ) ξ' l .reg}
    (seq : (g.both δ).ro ∨ ((g.both δ).det → Binds T .det c (fun x => r.den (γ, x))))
    (gen : ∀ tag, g.has tag → EffAt (EffSem.std he hi hw hl) tag (.arr B P Fx.one) γ D c q)
    (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (cont : Reserved.CEffReg L.wk r P δ) (tag : (g.both δ).has π) :
    Reserved.EffAtR π L D (Tree.bind c fun x => r.den (γ, x)) q :=
  Proofs.step_tag he hi hw hl h0 seq gen env known cont tag

variable {f : S.EOp} (sp : Spec I.toInterpretation f)
  (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G)
  {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}

theorem op {fr : Prop} (spec : sp.Valid fr)
    (gen : ∀ π, g.has π → ∀ γ, ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D, supp γ ⊆ D → supp h ⊆ D → (EffSem.std he hi hw hl).Ψ π _ D (I.act f (I.val v.lg γ)) h)
    (seq : RegionSeq (.op f v r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    Reserved.CEffReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  Proofs.op he hi hw hl h0 sp v e spec gen seq cont

theorem opFresh (spec : sp.Valid True)
    (gen : ∀ π, g.has π → ∀ γ, ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D, supp γ ⊆ D → supp h ⊆ D → (EffSem.std he hi hw hl).Ψ π _ D (I.act f (I.val v.lg γ)) h)
    (seq : RegionSeq (.op f v r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    Reserved.CEffReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  Proofs.opFresh he hi hw hl h0 sp v e spec gen seq cont

/-- The observed value is ghost. Use a separate return tree to prove the
prefix triple, without changing the context of the real continuation. -/
theorem observe {U : Assn I.toInterpretation (B :: Γ)} {r : CTm T (B :: Γ) ξ.g l .reg}
    (w : Tm S .pure Γ B)
    (functional : ∀ γ, (((liftA T (U.subst w)).star F).sat γ).Nonempty → (U.fam γ).Functional)
    (gen : ∀ π, g.has π → ∀ γ, (((liftA T (U.subst w)).star F).sat γ).Nonempty →
      ∀ h ∈ (U.subst w).sat γ, ∀ D, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std he hi hw hl).Ψ π _ D (I.observe B (U.fam γ)) h)
    (seq : RegionSeq (.observe B U r) (g.both δ))
    (cont : Reserved.CEffReg L.wk r (((liftA T (U.subst w)).star F).wk.and (Assn.eqTop w)) δ) :
    Reserved.CEffReg L (.observe B U r) ((liftA T (U.subst w)).star F) (g.both δ) :=
  Proofs.observe he hi hw hl h0 w functional gen seq cont

end SSA.RunEffects.Judgment
