module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservationRelay.Replay

/-!
# Preserving base judgments while passing observation witnesses to labels

Independent proofs using Neel Krishnaswami's *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/base-observation-relays.md`.
-/

public section
namespace SSA.BasePreservation.ObservationRelay
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {i : sig.CTy}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {P : Assn (model N) Γ}
  {m : Mode} {ε : Fx} {b : Bool} {R : Rule → Prop}

/-- The transformation commutes with simultaneous value substitution. -/
theorem relay_subst (b : Bool) (u : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    relay b (u.subst σ) = (relay b u).subst σ :=
  Proofs.reindex b u σ

/-- Keep all 123 rules. Leave allocation continuations and parallel nodes alone. -/
theorem region (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (relay false r) P ε) ∧ Proven (.eqReg L r (relay false r) P) :=
  Proofs.region (fun _ => rfl) (toOn d)

/-- Preserve the whole entry record and derive the original label equation,
even at a meet, an existential, or a well-founded recursive label. -/
theorem label (d : Proven (.lab m L t M)) :
    Proven (.lab m L (relay false t) M) ∧ Proven (.eqLab L t (relay false t) M) :=
  Proofs.label (fun _ => rfl) (toOn d)

/-- With ordinary allocation, descend into its continuation too. -/
theorem region_through (no : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.reg m L r P ε)) :
    Proven (.reg m L (relay true r) P ε) ∧ Proven (.eqReg L r (relay true r) P) :=
  Proofs.region (fun h => (no h).elim) d

/-- The corresponding result for label terms. -/
theorem label_through (no : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.lab m L t M)) :
    Proven (.lab m L (relay true t) M) ∧ Proven (.eqLab L t (relay true t) M) :=
  Proofs.label (fun h => (no h).elim) d

end SSA.BasePreservation.ObservationRelay
