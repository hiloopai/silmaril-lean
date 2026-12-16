module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Defs
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Generators

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

/-- Turn the primitive specification law into locality in the ghost-extended machine. -/
theorem local_action (hW : NomSepAlg.W1 𝔸 W) (h9 : I9 Sg) (f : S.EOp)
    (a : I.ty (S.esrc f)) (b : I.ty (Sg.sp f).G) :
    Local I.M (I.act f a) ((Sg.sp f).pre a b) :=
  Proofs.local_action hW h9 f a b

/-- The port's global step law implies (I9) on the precondition of
every valid specification. -/
theorem i9_of_localAct (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : ∀ a, I.mach.LocalAct a) : I9 Sg :=
  Proofs.i9_of_localAct hE hW hSg ha

/-- Both action rules, with freshness available when specified. -/
theorem region_op (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (h9 : I9 Sg) {f : S.EOp} (hsp : (Sg.sp f).Valid (Sg.fresh f))
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) (F : Assn I Γ)
    {r : RTm I (S.etrg f :: Γ) l .reg}
    (hr : ∀ γ x p, p ∈ (((Sg.sp f).postAt v e).star F.wk).sat (γ, x) →
      (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) → LocalAt I.M (r.den (γ, x)) p) :
    Region (.op f v r) (((Sg.sp f).preAt v e).star F) :=
  Proofs.region_op hE hI hW h9 hsp v e F hr

/-- Determinate exhale removes the prescribed part, independently of the frame. -/
theorem region_exhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : Region r (F.wk.and (Assn.eqTop e))) :
    Region (.exhale A P r) ((P.subst e).star F) :=
  Proofs.region_exhale hE hI hW e hdet hr

/-- Functional observation reads the same witness in every frame. -/
theorem region_observe (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r : RTm I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : Region r (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    Region (.observe A P r) ((P.subst e).star F) :=
  Proofs.region_observe hE hI hW e hfun hr

/-- Name generation is local modulo restriction. -/
theorem region_new (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {P : Assn I Γ} {r : RTm I (.base I.loc :: Γ) l .reg}
    (hr : Region r (P.wk.and Assn.fresh)) : Region (.new r) P :=
  Proofs.region_new hE hI hW hr

end SSA.LocalOutcomes
