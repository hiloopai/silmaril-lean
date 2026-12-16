module

public import Silmaril.SSA.BasePreservation.Invariant.Defs
import Silmaril.Proofs.SSA.BasePreservation.Invariant.RoundTrip
import Silmaril.Proofs.SSA.BasePreservation.Invariant.Failure

/-!
# Reverse stoup β can fail at the root, even in partial mode

New results for Neel Krishnaswami's *ssa-v2* (S7). See
`docs/projects/compilers/ssa-v2/comparisons/base-invariant.md`.
-/

public section

namespace SSA.BasePreservation.Invariant

open Nom Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {E : EffAlg (model N)}

/-- After substitution, the inner round trip is read-only. The entire program
releases the input and promises determinism and nonblocking. -/
theorem substituted :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (emptyExit N) ((receiver N (Γ := Γ)).ssubst (dispose N)) (cell N) Fx.detNb) :=
  Proofs.substituted

/-- The same typing when the receiver abstracts over the address. -/
theorem substituted_label :
    Der (specs N) (HeapTypicality.effects N)
      (.lab .tot (emptyExit N) ((entry N (Γ := Γ)).ssubst (dispose N)) (.arr loc (cell N) Fx.detNb)) :=
  Proofs.substituted_label

/-- The receiver in isolation is total and always jumps with the acquired cell. -/
theorem receiver_type :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr loc (cell N) .one) (receiver N (Γ := Γ)) (cell N) .none) :=
  Proofs.receiver_type

/-- No choice of mode, effect algebra or effect types the root expansion. -/
theorem no_region (γ : (model N).env (loc :: Γ)) (m : Mode) (ε : E.E (loc :: Γ)) :
    ¬ Der (specs N) E (.reg m (emptyExit N) (.slet (dispose N) (receiver N (Γ := Γ))) (cell N) ε) :=
  fun d => Proofs.reject_reg γ (Proofs.necessary d)

/-- Even the expanded label with no guarantees cannot be derived. -/
theorem no_label (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Der (specs N) E
      (.lab m (emptyExit N) (.slet (dispose N) (entry N (Γ := Γ))) (.arr loc (cell N) φ)) :=
  fun d => Proofs.reject_lab γ φ (Proofs.necessary d)

/-- No equation can supply the missing typing or bypass its presupposition. -/
theorem no_region_equation (γ : (model N).env (loc :: Γ)) (s : RTm (model N) (loc :: Γ) finish .reg) :
    ¬ Der (specs N) E (.eqReg (emptyExit N) (.slet (dispose N) (receiver N)) s (cell N)) :=
  fun d => Proofs.reject_reg γ (Proofs.necessary d).1

theorem no_label_equation (γ : (model N).env Γ) (s : RTm (model N) Γ finish (.lab (.arr loc))) (φ : Fx) :
    ¬ Der (specs N) E (.eqLab (emptyExit N) (.slet (dispose N) (entry N)) s (.arr loc (cell N) φ)) :=
  fun d => Proofs.reject_lab γ φ (Proofs.necessary d).1

/-- Every typing of the substitution at this contract needs invariance,
even if mode and effect are free to change. -/
theorem needs_invariance (γ : (model N).env (loc :: Γ)) (m : Mode) (ε : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.reg m (emptyExit N) ((receiver N (Γ := Γ)).ssubst (dispose N)) (cell N) ε) :=
  fun d => no_region (E := HeapTypicality.effects N) γ m ε (Expansion.expand_reg d).1

theorem label_needs_invariance (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) Standard.NoInv
      (.lab m (emptyExit N) ((entry N (Γ := Γ)).ssubst (dispose N)) (.arr loc (cell N) φ)) :=
  fun d => no_label γ m φ (Expansion.expand_lab d).1

end SSA.BasePreservation.Invariant
