module

public import Silmaril.SSA.RecordBasis.Defs

/-! # Witness substitution on compatible inputs

Independent results about Neel Krishnaswami's *ssa-v2*, base §4.11 and
theory §1.9. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessElimination
open SSA.Std Ref RecordSaturation RecordBasis

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- Use an expression from the original environment as a witness.
The arrow argument is newer than the witness. -/
def fiber (P : Assn (model N) (A :: Y :: Γ)) (e : Tm sig .pure Γ Y) :=
  P.substS ((Subst.id Γ).cons e).lift

/-- Keep components containing some input with no subheap admitted by this
expression. Connectivity is at fixed environment and arrow argument. -/
def missed (P : Assn (model N) (A :: Y :: Γ)) (e : Tm sig .pure Γ Y) :=
  spread (hidden P) (diff (hidden P) ((fiber P e).star .top))

/-- An entire component remains precisely when every listed expression
misses some input in it. The missed inputs need not be the same. -/
def remaining (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :
    Assn (model N) (A :: Γ) where
  sat δ := {w | w ∈ (hidden P).sat δ ∧ ∀ e ∈ es, w ∈ (missed P e).sat δ}
  smul_mem π δ w h :=
    ⟨(hidden P).smul_mem π δ w h.1, fun e a => (missed P e).smul_mem π δ w (h.2 e a)⟩

/-- A separate finite list at each entry. -/
def Covered : {k : sig.LTy} → LTyR (model N) (Y :: Γ) k → Prop
  | _, .arr _ P _ => ∃ es, (remaining P es).Entails .bot
  | _, .prod M U => Covered M ∧ Covered U
  | _, .top => True

end SSA.WitnessElimination
