module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EraseEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 𝒟 W}

open Ref

namespace LTm

variable {T : ThrModel I.toInterpretation 𝒩} {Γ Γ' Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Γ'} {L : S.LTy}
    {P : S.CTy}

/-- A renaming of an embedded term: the embedding along the composite on the computational
variables. -/
theorem embTo_ren (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) (τ : MRen ξ ζ) :
    (LTm.embTo T u ξ ρ).ren τ = LTm.embTo T u ζ (ρ.comp τ.val) :=
  proof_embTo_ren u ρ τ

/-- **An embedded term does not have a ghost variable.** -/
theorem embTo_wkG {A : S.Ty} (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) :
    (LTm.embTo T u ξ ρ).wkG (A := A) = LTm.embTo T u ξ.g ρ :=
  proof_embTo_wkG u ρ

theorem embAt_wkG {A : S.Ty} (u : LTm S ξ.ctx L P) :
    (LTm.embAt T ξ u).wkG (A := A) = LTm.embAt T (ξ.g (A := A)) u :=
  proof_embAt_wkG u

end LTm

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

/-- The erasure of an embedded term is the term, along the renaming. -/
theorem CTm.erase_embTo {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (u : LTm S Δ l P)
    (ρ : Ren Δ ξ.ctx) : (LTm.embTo T u ξ ρ).erase = some (u.ren ρ) := by
  induction u generalizing Γ with
  | _ => simp_all [LTm.embTo, CTm.erase, LTm.ren]

/-- **The erasure of a term of λ_lab, as a term of the calculus, is the term.** -/
theorem CTm.erase_embAt {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (u : LTm S ξ.ctx l P) :
    (LTm.embAt T ξ u).erase = some u := by
  rw [LTm.embAt, CTm.erase_embTo, LTm.ren_id]

/-- The steps of `observe-discard` are closed under substitution. -/
theorem CTm.ObsDiscard.substClosed : (CTm.ObsDiscard (T := T)).SubstClosed := by
  intro Γ Δ ξ ζ l P u u' σ h
  cases h with
  | mk A Q r => simp only [CTm.subst, CTm.subst_wkG]; exact .mk _ _ _

section Steps

variable {Rel : CTmRel T} {Γ Γ' : Ctx S} {ξ : Comp Γ} {ξ' : Comp Γ'} {l l' : S.LTy}
  {P P' : S.CTy}

theorem CTm.Steps.trans {u u' u'' : CTm T Γ ξ l P} (h : CTm.Steps Rel u u')
    (h' : CTm.Steps Rel u' u'') : CTm.Steps Rel u u'' :=
  CTm.Steps.proof_trans h h'

/-- Steps under a former that keeps one step. -/
theorem CTm.Steps.map (f : CTm T Γ ξ l P → CTm T Γ' ξ' l' P')
    (hf : ∀ u u', CTm.Cong Rel u u' → CTm.Cong Rel (f u) (f u')) {u u' : CTm T Γ ξ l P}
    (h : CTm.Steps Rel u u') : CTm.Steps Rel (f u) (f u') :=
  CTm.Steps.proof_map f hf h

end Steps

/-- The tree of an action of the signature has that action alone. -/
theorem ThrModel.acts_act (T : ThrModel I.toInterpretation 𝒩) (f : S.EOp) (a : I.ty (S.esrc f)) :
    Machine.Acts T.RealNode (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f a)) :=
  ThrModel.proof_acts_act T f a

/-- **The erasure has no ghost step**: every action of the tree of an embedded term of λ_lab is an
action of the signature of the model. -/
theorem _root_.SSA.Designated.LTm.den_embTo_real :
    {Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (u : LTm S Δ l P) → {Γ : Ctx S} → (ξ : Comp Γ) →
    (ρ : Ren Δ ξ.ctx) → (γ : I.env Γ) → CSemReal T l P ((LTm.embTo T u ξ ρ).den γ) :=
  @_root_.SSA.Designated.LTm.proof_den_embTo_real 𝔸 _ _ S 𝒟 𝒩 W _ I T

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **The erasure is reached by steps of `observe-discard`**, each at a subterm: a term with no
thread former goes to its erasure, as a term of the calculus at its marking. -/
theorem CTm.erase_steps {P : S.CTy} {t : CTm T Γ ξ l P} {u : LTm S ξ.ctx l P}
    (h : t.erase = some u) : CTm.Steps CTm.ObsDiscard t (LTm.embAt T ξ u) :=
  CTm.proof_erase_steps h

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

/-- **The equation follows every typing for `observe-discard`**, by (S7): the body has the type of
the `observe`, with the rules of its typing. -/
theorem CTm.ObsDiscard.follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν CTm.ObsDiscard :=
  CTm.ObsDiscard.proof_follows hS hI hE hE'

end Follows

variable (hP : CRuleD16.HasPart R) {μ : Mode} {L : LTyR T.parts Γ l}

include hS hI hE hE' hP

/-- **A typed region is equal to its erasure** ((S12), for a region with no thread former): from
a typing of `r` at `P`, in a mode that `ν` is below, the equation `r = ⌊r⌋ : P` is derivable, and
`⌊r⌋` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of
that of `r`. -/
theorem CDerOn.erase_reg {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    CDer Sg 𝓔 Ax (.eqReg b L r (LTm.embAt T ξ u) P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg ν L (LTm.embAt T ξ u) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') hν (CTm.erase_steps hu)

/-- **A typed label term is equal to its erasure.** -/
theorem CDerOn.erase_lab {k : S.LTy} {t : CTm T Γ ξ l (.lab k)} {u : LTm S ξ.ctx l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hu : t.erase = some u) :
    CDer Sg 𝓔 Ax (.eqLab b L t (LTm.embAt T ξ u) M) ∧ CDerOn Sg 𝓔 Ax R (.lab ν L (LTm.embAt T ξ u) M) :=
  h.follows_steps_lab hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') hν (CTm.erase_steps hu)

/-- **(S12), for a region with no thread former: a typed region and its erasure have the same
runs in every program.**  They are equal by programs with holes on the machine of threads, if the
specifications of the actions are valid, the effect algebra is right about the actions
(`CEffAlg.ActValid`), and the two sides of each axiom are equal at the type when they are valid. -/
theorem CDerOn.erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill (LTm.embAt T ξ u)) :=
  CDerOn.ctxEq_inner hEq hNI hW1 hLoc hSg hAx h𝓔
    (CDer.toOn
      (h.erase_reg hS hI hE hE' hP (b := false) (Mode.Below.refl μ) hu).1)

end Ref

end SSA.Designated
