module

public import Silmaril.SSA.FeedbackMeet.Limits.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Cover
import Silmaril.Proofs.SSA.FeedbackMeet.Limits.Edges

/-! # Conflicting inputs that recur prevent finite backward propagation

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Limits.Proofs

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
open Nom SepAlg
variable {γ : I.env Γ}
variable {K : LTyR I Γ j} {U T M V B D : LTyR I Γ k}
    {r : RTm I Γ (.prod j k) (.lab k)} {c d : Parts I k}

theorem impossible (em : I.M.Equivariant) (sound : ∀ {i : Judg I E}, Der Sg E i → i.Valid)
    {C : Set (Parts I k)} (h : Persistent r γ M V C) (hc : c ∈ C) (ok : c.accepts γ D) :
    ¬ Reach Sg E K r B M V D := by
  intro f
  induction f generalizing c with
  | left => exact (h c hc).1 ok
  | right => exact (h c hc).2.1 ok
  | frame _ _ i ih => exact ih hc (frame i ok)
  | cover _ _ cov l r =>
    obtain ⟨_, _, _, _, _, _, a, b, _⟩ := (h c hc).2.2
    exact (cover a b cov ok).elim (l hc) (r hc)
  | next _ _ typed ih =>
    obtain ⟨d, hd, run⟩ := (h c hc).2.2
    exact ih hd (next em (ValidLab.typ (sound (typed.frameLab .top))) run ok)
  | calls _ _ _ eq typed l r =>
    obtain ⟨d, hd, run⟩ := (h c hc).2.2
    rw [eq] at run
    exact (calls em (ValidLab.typ (sound (typed.frameLab .top))) run ok).elim (l hd) (r hd)

end SSA.FeedbackMeet.Limits.Proofs
