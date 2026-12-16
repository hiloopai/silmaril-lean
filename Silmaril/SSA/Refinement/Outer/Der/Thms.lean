module

public import Silmaril.SSA.Refinement.Outer.Det.Thms
public import Silmaril.SSA.Refinement.Outer.Der.Defs
public import Silmaril.SSA.Refinement.Guarded.Runs.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Derivation

/-!
# Soundness on runs of guarded equations with determinacy

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {j : CJudg T 𝓔}

/-- Use any admitted one-step rule, with extended derivations for its premises. -/
theorem DerDet.step {c : CRuleD16} (h : CStep Sg 𝓔 Ax (DerDet Sg 𝓔 Ax) c j)
    (ok : Allowed j c ∨ (j.flag = true ∧ c = .det)) : DerDet Sg 𝓔 Ax j :=
  .next ok h (fun _ hi => hi)

theorem DerDet.original (h : DerDet Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j :=
  Proofs.originalDet h

theorem DerDet.sound (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax) (h : DerDet Sg 𝓔 Ax j) :
    j.Sem (fun _ => H.outer T) H.eff :=
  Proofs.soundDet H inputs h

theorem EquationDet.sound (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax) {e : CEqJ T}
    (h : EquationDet Sg 𝓔 Ax e) : e.Holds (H.outer T) := by
  cases e <;> exact DerDet.sound H inputs h

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r t : CTm T Γ ξ l .reg} {ε ε' : 𝓔.E Γ}

/-- Syntactically keep both nonblocking premises of the original rule. -/
theorem EquationDet.det (hr : CDer Sg 𝓔 Ax (.reg .part L r P ε)) (nb : 𝓔.pred .nb ε)
    (ht : CDer Sg 𝓔 Ax (.reg .tot L t P ε')) (dt : 𝓔.pred .det ε') (nb' : 𝓔.pred .nb ε')
    (eq : EquationDet Sg 𝓔 Ax (.reg L (CTm.choice r t) t P)) :
    EquationDet Sg 𝓔 Ax (.reg L r t P) :=
  DerDet.step (.det (.guarded (.base rfl hr)) nb (.guarded (.base rfl ht)) dt nb' eq)
    (.inr ⟨rfl, rfl⟩)

variable (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax)
include H inputs

theorem EquationDet.region_runs (h : EquationDet Sg 𝓔 Ax (.reg L r t P)) :
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (r.den γ) (t.den γ) q.1 :=
  fun γ q hq D hg hp => ((rel_iff monotone_const).mp (h.sound H inputs γ q hq D hg hp)).2.2

theorem EquationDet.label_runs {M : LTyR T.parts Γ k} {a b : CTm T Γ ξ l (.lab k)}
    (h : EquationDet Sg 𝓔 Ax (.lab L a b M)) :
    ∀ γ v, ∀ q ∈ M.at γ v, ∀ D : Finset 𝔸, supp γ ∪ supp v ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (a.den γ v) (b.den γ v) q.1 :=
  fun γ v q hq D hg hp => ((rel_iff monotone_const).mp (h.sound H inputs γ v q hq D hg hp)).2.2

end Ref.Guarded

end SSA.Interpreted
