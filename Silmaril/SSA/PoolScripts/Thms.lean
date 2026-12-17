module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, SC Unif §4.15 (T1–3).
See the [guide](../../../docs/ssa/ssa-v2/comparisons/pool-scripts.md). -/

public section
namespace SSA.PoolScripts

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

/-- Previously exposed names remain exposed. -/
theorem Script.seen_mono (w : Script A W F X) (D : Finset A) : Monotone (w.seen D) :=
  Proofs.seen_mono w D

/-- One read of the literal template, including the exact learnt set. -/
theorem Read.literal {allow : FinPerm A → Prop} (ok : allow 1) (h : w.active i) :
    Read w D allow (w.atPos D i) (w.line i).made (w.line i).learnt
      (w.line i).label true (w.atPos D (i+1)) :=
  Proofs.read_id ok h

/-- Two readings at the same cursor agree pointwise on the visible names. -/
theorem agrees (h : π • w.atPos D i = ρ • w.atPos D i) :
    ∀ a ∈ w.seen D i, π a = ρ a :=
  Proofs.agrees h

/-- The cursor remembers no names of future moves. -/
theorem supports_at (h : Supports (↑(w.seen D i) : Set A) (w.frame i)) :
    Supports (↑(w.seen D i) : Set A) (w.atPos D i) :=
  Proofs.supports_at h

/-- The explicit visible support bounds suffice for the order on runs. -/
theorem Visible.named (h : Visible w D) : (w.test D).Named D :=
  Proofs.named h

/-- For a word or stream, the visible bounds are also necessary for a named test
with supported start. -/
theorem visible_iff (down : ∀ i, w.active (i+1) → w.active i) :
    Visible w D ↔ (w.test D).Named D ∧ Supports (↑D : Set A) (w.atPos D 0) :=
  Proofs.visible_iff down

/-- The image at the next position determines the entire visible event.
Additional names in the scheduler’s learnt set need not be fixed. -/
theorem event_agrees (h : Visible w D) (hi : w.active i)
    (he : π • w.atPos D (i+1) = ρ • w.atPos D (i+1)) :
    (w.line i).made.map π.toEmbedding = (w.line i).made.map ρ.toEmbedding ∧
      π • (w.line i).label = ρ • (w.line i).label :=
  Proofs.event_agrees h hi he

end SSA.PoolScripts
