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

end SSA.NamedRunScripts
