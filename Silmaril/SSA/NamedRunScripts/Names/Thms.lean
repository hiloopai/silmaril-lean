module

public import Silmaril.SSA.NamedRunScripts.Defs
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.NamedRunScripts.Names

/-! Exact cursor supports and equivariance for Krishnaswami's (T1) script. -/

public section

namespace SSA.NamedRunScripts

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D H : Finset A} {i : ℕ} {π ρ : FinPerm A}

/-- The frame at a reached position uses only names exposed so far. -/
theorem frame_support (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑(w.seen D i) : Set A) (w.frame i) :=
  Proofs.frame_support h live

/-- A renamed cursor forces the images of all earlier names into any
finite support, even when the frame has forgotten some of them. -/
theorem cursor_names (h : Supports (↑H : Set A) (π • w.atPos D i)) :
    (w.seen D i).map π.toEmbedding ⊆ H :=
  Proofs.cursor_names h

/-- Exact least finite support at every position of a visible prefix. -/
theorem cursor_support_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    Supports (↑H : Set A) (π • w.atPos D i) ↔ (w.seen D i).map π.toEmbedding ⊆ H :=
  Proofs.cursor_support_iff h live

/-- A new spelling can be used at the next read exactly when it agrees
with the current spelling on all names exposed up to this cursor. -/
theorem cursor_eq_iff (h : Visible w D) (live : ∀ k < i, w.active k) :
    π • w.atPos D i = ρ • w.atPos D i ↔ ∀ a ∈ w.seen D i, π a = ρ a :=
  Proofs.cursor_eq_iff h live

/-- The move relation and part projection are equivariant under every
finite permutation. No bound on the union of the names of the script is needed. -/
theorem named (h : Visible w D) : (observer w D).Named ∅ :=
  Proofs.named h

/-- Exactly one move template up to renaming at each live cursor. All
earlier images must agree. Unseen names use one common permutation across
the new cursor, both sets and the label. A disabled position has no move. -/
theorem move_iff (h : Visible w D) (live : ∀ k < i, w.active k)
    {B N : Finset A} {l : MvLbl A W F X} {b : Bool} {y : Cursor A W F} :
    (observer w D).move (π • w.atPos D i) B N l b y ↔
      w.active i ∧ b = true ∧ ∃ ρ : FinPerm A,
        (∀ a ∈ w.seen D i, π a = ρ a) ∧ B = (w.line i).made.map ρ.toEmbedding ∧
        N = (w.line i).learnt.map ρ.toEmbedding ∧ l = ρ • (w.line i).label ∧
        y = ρ • w.atPos D (i+1) :=
  Proofs.move_iff h live

/-- In any named environment, a move making a name outside a finite
support containing the permanent names has another spelling from the
same state. Literal uniqueness of the made set would rule this out. -/
theorem alternative {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    {x y : E.Q} {B N : Finset A} {l : MvLbl A W F X} {b : Bool}
    (h : E.Named D) (sub : D ⊆ H) (hx : Supports (↑H : Set A) x)
    (m : E.move x B N l b y) (newName : ¬ B ⊆ H) :
    ∃ τ : FinPerm A, (∀ a ∈ H, τ a = a) ∧ B.map τ.toEmbedding ≠ B ∧
      E.move x (B.map τ.toEmbedding) (N.map τ.toEmbedding) (τ • l) b (τ • y) :=
  Proofs.alternative h sub hx m newName

end SSA.NamedRunScripts
