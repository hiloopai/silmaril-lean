module

public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Defs
public import Silmaril.SSA.BaseInsertion.Signature.Thms
import Silmaril.Proofs.SSA.BaseInsertion.Signature.VectorRules.Sound

/-! # Inference with typed heap schemas and arbitrary fresh vectors

New results for Neel Krishnaswami’s *ssa-v2*, §§3.10, 4.1, 4.7–4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature
open Ref BaseStructure FreshRefill BaseObservations
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {k : sig.LTy} {A : sig.Ty} {j : Judg (model N) (effects N)}
local notation "Md" => model N

/-- All 123 base rules and all 16 typed action schemas remain available. -/
theorem WithActions.toVectors (d : WithActions j) : WithVectors j := Proofs.ofActions d

/-- The inline specification statement has exactly the same tree as a call
to the vector specification with an explicit continuation. -/
theorem vectorCall_den (n : ℕ) (P : Assn Md Γ) (Q : Assn Md (A :: context Md n Γ))
    (r : RTm Md (A :: Γ) k .reg) (γ : (Md).env Γ) :
    (vectorCall n P Q r).den γ = (RTm.slet (.lam r) (Vector.statement n P Q)).den γ :=
  Proofs.den_call n P Q r γ

/-- The three-flag algebra is its own projection. -/
theorem flagLaws : FlagLaws (effects N) := Proofs.standardFlags

namespace Graded

variable {E : EffAlg (model N)} {i : Judg (model N) E}

/-- All ordinary derivations embed, with their original region grades. -/
theorem of_der (d : Der (specs N) E i) : Graded i :=
  induction_step (fun _ _ _ h => .infer h (fun _ v => v.2)) (toOn d)

/-- Under the predicate laws, keep every term and assertion and erase
only information beyond the three flags. -/
theorem project (l : FlagLaws E) (d : Graded i) : WithVectors (flags i) := Proofs.project l d

/-- A failure in the flag calculus excludes the same weakening for
*any* region grades with these projections. -/
theorem not_wk (l : FlagLaws E) (B : sig.Ty) (h : ¬ WithVectors (wk B (flags i))) : ¬ Graded (wk B i) :=
  fun d => h (Proofs.flags_wk l B i ▸ d.project l)

/-- Instantiate any schema with arbitrary actuals and a frame. The two
partial typings are presupposed at the conclusion, as in §4.1. -/
theorem schema {L : LTyR Md Γ k} {P : Assn Md Γ} {r s : RTm Md Γ k .reg}
    {a b : E.E Δ} (h : HeapRule P r s ∨ HavocRule P r s) (σ : Subst Γ Δ) (F : Assn Md Δ)
    (hr : Graded (E := E) (.reg .part ((L.substS σ).star F) (r.subst σ) ((P.substS σ).star F) a))
    (hs : Graded (E := E) (.reg .part ((L.substS σ).star F) (s.subst σ) ((P.substS σ).star F) b)) :
    Graded (E := E) (.eqReg ((L.substS σ).star F) (r.subst σ) (s.subst σ) ((P.substS σ).star F)) :=
  .equation (h.imp (fun u => u.inst σ F) (fun u => u.inst σ F)) hr hs

end Graded

namespace WithVectors

/-- Soundness includes all frames, nominal returns and possible divergence. -/
theorem sound (d : WithVectors j) : j.Valid := Proofs.vector_sound d

/-- Redirecting the extra action to store a pointer to any location variable
in scope preserves derivability. Assertions, mode and grades are unchanged. -/
theorem redirect (d : WithVectors j) (x : Var (ctx j) loc) : WithVectors (redirected j x) :=
  Proofs.vector_redirect d x

/-- A necessary semantic test for each of the four syntactic judgments. -/
theorem valid_redirect (d : WithVectors j) (x : Var (ctx j) loc) : (redirected j x).Valid :=
  (d.redirect x).sound

end WithVectors

/-- Semantic validity depends only on the projected grades. -/
theorem Graded.sound {E : EffAlg Md} {i : Judg Md E} (l : FlagLaws E) (d : Graded i) : i.Valid := by
  have h := WithVectors.sound (d.project l)
  cases i <;> exact h

end SSA.BaseInsertion.Signature
