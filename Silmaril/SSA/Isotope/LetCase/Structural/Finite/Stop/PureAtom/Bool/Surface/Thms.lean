module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface

/-! # Cofactor compilation of adaptive Boolean programs

The grammar is `AProg`. A program queries declared-pure Boolean primitives
on argument expressions that select symbolic constructors by prior answers,
branches on prior answers, and ends in query-free native leaves.

- Decode (`decode`): under any literal history covered by the key table, a
  program's native readback with the history substituted equals the
  fixed-key tree it compiles to.
- The proof is by induction on the program, using Shannon expansion
  (`let_expand`), case on literals, and pure typed substitution of literal
  histories. It is uniform: no per-program replay is supplied.
- Replay (`replay`) is the empty-history case. With distinct keys, `surface_iff`
  follows from `replay_iff`: two covered programs are valid-equal exactly when
  natively equal.

The key table is explicit, and `Covered` must be proved for each program.
Repeated keys reached by different paths are interned to one table index.
Not covered: arguments depending on effectful replies; leaves depending on
the history except through `branch`; and sums other than `unit + unit`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α} {k : Nat}

/-- Under a covered literal history, a program equals its compiled tree. -/
theorem decode (ops : Fin k → Φ) (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) {h : Nat}
    (σ : Fin h → Bool) (P : AProg Φ pe Δ A h) (cov : P.Covered ops args idx σ) :
    AbortEquiv pe Γ₀ Δ (P.term.bsubst (litSubst σ)) (leafRaw ops args (P.compile idx σ)) A :=
  BoolProofs.decode ops args idx σ P cov

/-- A covered program replays natively to its compiled fixed-key tree. -/
theorem replay (ops : Fin k → Φ) (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) (P : AProg Φ pe Δ A 0)
    (cov : P.Covered ops args idx Fin.elim0) :
    AbortEquiv pe Γ₀ Δ P.term (leafRaw ops args (P.compile idx Fin.elim0)) A :=
  BoolProofs.replay ops args idx P cov

/-- Covered surface programs are valid-equal exactly when natively equal. -/
theorem surface_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (ops : Fin k → Φ) (hf : ∀ i, IsPure pe (ops i))
    (htrg : ∀ i, instrTrg (τ := Ty α) (ops i) = boolTy)
    (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (hkey : Function.Injective fun i =>
      (ops i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (args i)).eval (codeEnv hΔ))))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) (P Q : AProg Φ pe Δ A 0)
    (hP : P.Covered ops args idx Fin.elim0) (hQ : Q.Covered ops args idx Fin.elim0)
    (d : Derivation Φ Γ₀ Δ P.term A) (e : Derivation Φ Γ₀ Δ Q.term A) :
    AbortEquiv pe Γ₀ Δ P.term Q.term A ↔ ValidAt pe d e :=
  BoolProofs.surface_iff hps hΔ ops hf htrg args hkey idx P Q hP hQ d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
