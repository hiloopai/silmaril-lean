module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseEq.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EraseEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModelD16 I} {Γ Γ' Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Γ'} {L : S.LTy} {P : S.CTy}

/-- A renaming of an embedded term: the embedding along the composite on the computational
variables. -/
theorem embTo_ren (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) (τ : MRen ξ ζ) :
    (u.embTo T ξ ρ).ren τ = u.embTo T ζ (ρ.comp τ.val) :=
  proof_embTo_ren u ρ τ

/-- **An embedded term does not have a ghost variable.** -/
theorem embTo_wkG {A : S.Ty} (u : LTm S Δ L P) (ρ : Ren Δ ξ.ctx) :
    (u.embTo T ξ ρ).wkG (A := A) = u.embTo T ξ.g ρ :=
  proof_embTo_wkG u ρ

theorem embAt_wkG {A : S.Ty} (u : LTm S ξ.ctx L P) :
    (u.embAt T ξ).wkG (A := A) = LTm.embAt T (ξ.g (A := A)) u :=
  proof_embAt_wkG u

end LTm

namespace Ref

variable {T : ThrModelD16 I}

/-- The erasure of an embedded term is the term, along the renaming. -/
theorem CTm9BA.erase_embTo {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (u : LTm S Δ l P)
    (ρ : Ren Δ ξ.ctx) : (u.embTo T ξ ρ).erase = some (u.ren ρ) := by
  induction u generalizing Γ with
  | _ => simp_all [LTm.embTo, CTm9BA.erase, LTm.ren]

/-- **The erasure of a term of λ_lab, as a term of the calculus, is the term.** -/
theorem CTm9BA.erase_embAt {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} (u : LTm S ξ.ctx l P) :
    (u.embAt T ξ).erase = some u := by
  rw [LTm.embAt, CTm9BA.erase_embTo, LTm.ren_id]

/-- The steps of `observe-discard` are closed under substitution. -/
theorem CTm9BA.ObsDiscard.substClosed : (CTm9BA.ObsDiscard (T := T)).SubstClosed := by
  intro Γ Δ ξ ζ l P u u' σ h
  cases h with
  | mk A Q r => simp only [CTm9BA.subst, CTm9BA.subst_wkG]; exact .mk _ _ _

section Steps

variable {Rel : CTmRel9BA T} {Γ Γ' : Ctx S} {ξ : Comp Γ} {ξ' : Comp Γ'} {l l' : S.LTy}
  {P P' : S.CTy}

theorem CTm9BA.Steps.trans {u u' u'' : CTm9BA T Γ ξ l P} (h : CTm9BA.Steps Rel u u')
    (h' : CTm9BA.Steps Rel u' u'') : CTm9BA.Steps Rel u u'' :=
  CTm9BA.Steps.proof_trans h h'

/-- Steps under a former that keeps one step. -/
theorem CTm9BA.Steps.map (f : CTm9BA T Γ ξ l P → CTm9BA T Γ' ξ' l' P')
    (hf : ∀ u u', CTm9BA.Cong Rel u u' → CTm9BA.Cong Rel (f u) (f u')) {u u' : CTm9BA T Γ ξ l P}
    (h : CTm9BA.Steps Rel u u') : CTm9BA.Steps Rel (f u) (f u') :=
  CTm9BA.Steps.proof_map f hf h

end Steps

/-- The tree of an action of the signature has that action alone. -/
theorem ThrModelD16.acts_act (T : ThrModelD16 I) (f : S.EOp) (a : I.ty (S.esrc f)) :
    Machine.Acts T.RealNode (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f a)) :=
  ThrModelD16.proof_acts_act T f a

/-- **The erasure has no ghost step**: every action of the tree of an embedded term of λ_lab is an
action of the signature of the model. -/
theorem _root_.SSA.LTm.den_embTo_real :
    {Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (u : LTm S Δ l P) → {Γ : Ctx S} → (ξ : Comp Γ) →
    (ρ : Ren Δ ξ.ctx) → (γ : I.env Γ) → CSemReal T l P ((u.embTo T ξ ρ).den γ) :=
  @_root_.SSA.LTm.proof_den_embTo_real 𝔸 _ _ S W _ I T

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **The erasure is reached by steps of `observe-discard`**, each at a subterm: a term with no
thread former goes to its erasure, as a term of the calculus at its marking. -/
theorem CTm9BA.erase_steps {P : S.CTy} {t : CTm9BA T Γ ξ l P} {u : LTm S ξ.ctx l P}
    (h : t.erase = some u) : CTm9BA.Steps CTm9BA.ObsDiscard t (u.embAt T ξ) :=
  CTm9BA.proof_erase_steps h

variable {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

/-- **The equation follows every typing for `observe-discard`**, by (S7): the body has the type of
the `observe`, with the rules of its typing. -/
theorem CTm9BA.ObsDiscard.follows :
    ∀ j : CJudg9BA T 𝓔, CDerOn9BA Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν CTm9BA.ObsDiscard :=
  CTm9BA.ObsDiscard.proof_follows hS hI hE hE'

end Follows

variable (hP : CRuleD16.HasPart R) {μ : Mode} {L : LTyRD16 T.parts Γ l}

include hS hI hE hE' hP

/-- **A typed region is equal to its erasure** ((S12), for a region with no thread former): from
a typing of `r` at `P`, in a mode that `ν` is below, the equation `r = ⌊r⌋ : P` is derivable, and
`⌊r⌋` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of
that of `r`. -/
theorem CDerOn9BA.erase_reg {r : CTm9BA T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L r (u.embAt T ξ) P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn9BA Sg 𝓔 Ax R (.reg ν L (u.embAt T ξ) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP CTm9BA.ObsDiscard.substClosed
    (CTm9BA.ObsDiscard.follows hS hI hE hE') hν (CTm9BA.erase_steps hu)

/-- **A typed label term is equal to its erasure.** -/
theorem CDerOn9BA.erase_lab {k : S.LTy} {t : CTm9BA T Γ ξ l (.lab k)} {u : LTm S ξ.ctx l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hu : t.erase = some u) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L t (u.embAt T ξ) M) ∧ CDerOn9BA Sg 𝓔 Ax R (.lab ν L (u.embAt T ξ) M) :=
  h.follows_steps_lab hS hI hE hE' hP CTm9BA.ObsDiscard.substClosed
    (CTm9BA.ObsDiscard.follows hS hI hE hE') hν (CTm9BA.erase_steps hu)

/-- **(S12), for a region with no thread former: a typed region and its erasure have the same
runs in every program.**  They are equal by programs with holes on the machine of threads, if the
specifications of the actions are valid and the two sides of each axiom are equal at the type when
they are valid. -/
theorem CDerOn9BA.erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ},
      Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {r : CTm9BA T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA (u.embAt T ξ)) :=
  CDerOn9BA.ctxEq_inner hEq hNI hW1 hLoc hSg hAx
    (CDer9BA.toOn
      (h.erase_reg hS hI hE hE' hP (b := false) (Mode.Below.refl μ) hu).1)

end Ref

end SSA
