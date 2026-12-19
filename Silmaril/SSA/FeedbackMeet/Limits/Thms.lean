module

public import Silmaril.SSA.FeedbackMeet.Limits.Defs
public import Silmaril.SSA.RecordBasis.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Reduced
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Obstruction
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Cover

/-! # Conflicts that persist across recursive calls

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Limits

section
open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
open Nom SepAlg
variable {γ : I.env Γ}
variable {K : LTyR I Γ j} {U T M V B D : LTyR I Γ k}
    {r : RTm I Γ (.prod j k) (.lab k)} {c d : Parts I k}

/-- One side of an observable cover accepts both compatible parts after saturation. -/
theorem Parts.cover {f g w : W} (j₁ : Join c.p f w) (j₂ : Join c.q g w)
    (h : BaseRecordEquality.Covered U T) (p : c.accepts γ (U.meet T)) :
    c.accepts γ U ∨ c.accepts γ T :=
  Proofs.cover j₁ j₂ h p

/-- Any such family defeats all finite backward proofs, including those with two
separate call sites. This does not exclude a derivation of the label equation. -/
theorem Persistent.not_reached (em : I.M.Equivariant) (sound : ∀ {i : Judg I E}, Der Sg E i → i.Valid)
    {C : Set (Parts I k)} (h : Persistent r γ M V C) (hc : c ∈ C) (ok : c.accepts γ D) :
    ¬ Reach Sg E K r B M V D :=
  Proofs.impossible em sound h hc ok

end

open Ref Nom SepAlg SSA.Std RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
    {P Q : Assn (model N) (A :: Γ)} {δ : (model N).env (A :: Γ)}

/-- Each inhabited reduced union contains compatible footprints
that still require opposite choices after closing each side under framing. -/
theorem conflict (h : RecordBasis.Reduced P Q) (inh : ((P.or Q).sat δ).Nonempty) :
    ∃ p q f g w, p ∈ P.sat δ ∧ q ∈ Q.sat δ ∧ Join p f w ∧ Join q g w ∧
      p ∉ (Q.star .top).sat δ ∧ q ∉ (P.star .top).sat δ :=
  Proofs.conflict h inh

variable {j k : sig.LTy} {r : RTm (model N) Γ (.prod j k) (.lab k)}
    {K : LTyR (model N) Γ j} {B M V : LTyR (model N) Γ k}
    {Sg : Specs (model N)} {E : EffAlg (model N)}
    {x : (model N).lab k} {γ : (model N).env Γ} {p q f g w : Heap N}

/-- One possible unchanged jump on a common heap prevents every
finite backward argument, even if some executions return. -/
theorem stationary (sound : ∀ {i : Judg (model N) E}, Der Sg E i → i.Valid)
    (h : p ∈ M.at γ x) (h' : q ∈ V.at γ x) (a : Join p f w) (b : Join q g w)
    (s : p ∉ (close V).at γ x) (t : q ∉ (close M).at γ x)
    (e : (model N).M.ExitsTo (r.den γ x) w (Res.mk ∅ (.inr x, w))) :
    ¬ Reach Sg E K r B M V (M.meet V) :=
  Proofs.stationary sound h h' a b s t e

variable {r' : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A))} {φ ψ : Fx}

/-- On any inhabited reduced test, no round agreeing with the
feedback projection can discharge the test by finite propagation. -/
theorem identity (sound : ∀ {i : Judg (model N) E}, Der Sg E i → i.Valid)
    (h : RecordBasis.Reduced P Q) (inh : ((P.or Q).sat δ).Nonempty)
    (eq : AgreeLab r' (.snd .stoup) (.arr A (P.or Q) (φ.both ψ))) :
    ¬ Reach Sg E K r' (.arr A (P.or Q) (φ.both ψ)) (.arr A P φ) (.arr A Q ψ)
      (.arr A (P.or Q) (φ.both ψ)) :=
  Proofs.identity sound h inh eq

end SSA.FeedbackMeet.Limits
