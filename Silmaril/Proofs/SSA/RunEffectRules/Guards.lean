module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs

/-! Simple sufficient conditions for the local determinacy checks.
No condition on ro or nb through bind or feedback. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {r : CTm T Γ ξ l .reg} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {N : LTyR T.parts Γ k}

theorem regionSeq_of_tags (ok : δ.det → δ.ro) : RegionSeq r δ := by
  by_cases ro : δ.ro
  · cases r <;> first | exact trivial | exact .inl ro
  · cases r <;> first | exact trivial | exact .inr fun det => (ro (ok det)).elim

theorem labelSeq_of_tags (ok : ∀ γ e, (N.at γ e).Nonempty → (N.fx e).det → (N.fx e).ro) :
    LabelSeq t N := by
  cases t <;> try exact trivial
  all_goals
    intro γ e ne
    by_cases ro : (N.fx e).ro
    · exact .inl ro
    · exact .inr fun det => (ro (ok γ e ne det)).elim

theorem regionSeq_of_bind (seq : BindLaw T .det) : RegionSeq r δ := by
  cases r <;> first | exact trivial | exact .inr fun _ _ => seq _ _

theorem labelSeq_of_laws (seq : BindLaw T .det) (loop : IterLaw T .det) :
    LabelSeq t N := by
  cases t with
  | slet => exact fun _ _ _ => .inr fun _ => seq _ _
  | fix => exact fun _ _ _ => .inr fun _ => ⟨loop _, seq _ _⟩
  | _ => exact trivial

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- With model composition, only the invariant, primitive-law,
deterministic choice and unrestricted uniformity instances need tests. -/
theorem admissible_of_laws (seq : BindLaw T .det) (loop : IterLaw T .det)
    (other : ∀ c a, c = .roInv ∨ c = .law ∨ c = .det ∨ c = .fixUnif →
      R a.flag c → RunOrder.Ref.CStep Sg.lift 𝓔 Ax (RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R) c a → Guard c a) :
    Admissible Sg 𝓔 Ax R := by
  intro c a ok h
  cases c <;> try exact trivial
  case roInv => exact other _ _ (.inl rfl) ok h
  case law => exact other _ _ (.inr (.inl rfl)) ok h
  case det => exact other _ _ (.inr (.inr (.inl rfl))) ok h
  case fixUnif => exact other _ _ (.inr (.inr (.inr rfl))) ok h
  all_goals cases a <;> first | exact trivial | exact regionSeq_of_bind seq | exact labelSeq_of_laws seq loop

end SSA.RunEffects.Judgment.Proofs
