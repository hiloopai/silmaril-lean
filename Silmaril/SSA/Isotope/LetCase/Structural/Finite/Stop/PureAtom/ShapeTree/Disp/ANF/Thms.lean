module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF

/-! # Derivation-directed completeness for ANF programs

`aprog_iff`: at an atomic context, two independently given programs with
`AProg` witnesses (one structural witness per program node, none indexed by
shapes) are repaired-equivalent exactly when valid. The witnesses cover
requests with any reply type, pure tests with any payload types, pure binds
and product destructurings, all over pure argument expressions built from
variables, unit and nested declared-pure calls (product-generated results
become application nodes, sum results become tests). Compilation enumerates
every shape itself (`ANFProofs.compile`) and is natively equal to the
compiled tree's program; completeness then follows from `DispTree.disp_iff`.

Requirements: every declared-pure primitive returns a sum-generated type
(`PureSum`) that is product-generated or a sum (`PureShaped`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AProg

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Derivation-directed completeness for ANF programs.** -/
theorem aprog_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe)
    (hΔ : Atomic Δ) {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : AProg pe Δ C t) (hu : AProg pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ANFProofs.aprog_iff hps hT hΔ e₁ e₂ ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AProg
