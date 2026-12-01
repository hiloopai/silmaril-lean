module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

/-! # Declared-pure atom results at every bound context

Under `PureAtomic pe`, with the empty free context, repaired LetCase equality
at `pe` is exactly the unchanged class `Stop.Pure.ValidAt pe` at every bound
context (`abortEquiv_iff_validAt`). Atom-free or layered contexts are not
required. The proof eliminates the non-atom slots one at a time:
- exchange a non-atom slot to the newest position;
- split it by shape extensionality at `pe`;
- read the code-model environment back across the renaming and the shape
  opening.
Atomic contexts (`Mixed.abortEquiv_iff_validAt`) are the base case.

At a named free context, `NamedValidAt pe` equals `AmbientAt pe`, which
compares closings at the full closed context (`namedValidAt_iff_ambientAt`).
At the all-effectful test `false` these relations are the existing `NamedValid`
and `Ambient` (`namedValidAt_false_iff`, `ambientAt_false_iff`).

Not covered: declared-pure results other than atoms.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {A : Ty α}

/-- Equal code-model runs at every input reflect at every bound context. -/
theorem abortEquiv_of_crun (hpa : PureAtomic (α := α) (Φ := Φ) pe) {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (CVal α Φ) Γ, crun pe d ρ = crun pe e ρ) : AbortEquiv pe Γ₀ Γ t u A :=
  MixedProofs.abortEquiv_of_crun_general (SplitProofs.pureProduct_of_atomic hpa) d e eq

/-- Repaired LetCase with declared-pure atom results is sound and complete at
every bound context. -/
theorem abortEquiv_iff_validAt (hpa : PureAtomic (α := α) (Φ := Φ) pe)
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv pe Γ₀ Γ t u A ↔ ValidAt pe d e :=
  MixedProofs.abortEquiv_iff_validAt_general (SplitProofs.pureProduct_of_atomic hpa) d e

universe w

variable {ν : Type w} [DecidableEq ν] {Γ : Ctx ν (Ty α)} {β : BoundCtx (Ty α) n}

/-- Native repaired equations at a named context are sound for named validity. -/
theorem namedValidAt_of_abortEquiv {t u : Tm ν Φ n}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A)
    (h : AbortEquiv pe Γ β t u A) : NamedValidAt pe d e :=
  MixedProofs.namedValidAt_of_abortEquiv d e h

/-- Named validity at `pe` is the ambient relation at `pe`. -/
theorem namedValidAt_iff_ambientAt (hpa : PureAtomic (α := α) (Φ := Φ) pe) {t u : Tm ν Φ n}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValidAt pe d e ↔ AmbientAt pe Γ β t u A :=
  MixedProofs.namedValidAt_iff_ambientAt (SplitProofs.pureProduct_of_atomic hpa) d e

section AllEffectful

open scoped LetSeq.StraightLine.Structural

omit [HasEff Φ ε] in
theorem namedValidAt_false_iff {t u : Tm ν Φ n}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValidAt false d e ↔ Named.NamedValid d e :=
  Iff.rfl

omit [HasEff Φ ε] in
theorem ambientAt_false_iff {t u : Tm ν Φ n} :
    AmbientAt false Γ β t u A ↔ Named.Ambient Γ β t u A :=
  Iff.rfl

end AllEffectful

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General
