module

public import Silmaril.SSA.Refinement.Guarded.Runs.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.Specs.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-!
# Closed model and input obligations for the standard SC heap

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

open _root_.SSA.Std (sigD16)
open SC.Std (thr specs eff ax)

namespace Standard

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- Includes the no-empty-response law for the interpreted ghost observations. -/
theorem conditions : Conditions (SC.Std.model 𝔸) :=
  ⟨_root_.SSA.Std.equivariantD16, _root_.SSA.Std.noInventD16, Heap.w1,
    _root_.SSA.Std.localActD16, TypedEndpoints.standard_I0⟩

/-- The standard heap rules are admitted as input axioms. -/
theorem inputs : Inputs (specs 𝔸) (eff 𝔸) (ax 𝔸) :=
  ⟨SC.Std.specs_valid, SC.Std.eff_actValid 𝔸, fun h hx hy => SC.Std.teqAt_ax h hx hy⟩

/-- Standard-model soundness requires only the guarded derivation. -/
theorem sound {e : CEqJ (thr 𝔸)} (h : Equation (specs 𝔸) (eff 𝔸) (ax 𝔸) e) :
    e.Holds ((conditions 𝔸).outer (thr 𝔸)) :=
  h.sound (conditions 𝔸) (inputs 𝔸)

/-- The outer semantics cannot justify the inner effect-transfer rule
even for the standard inputs. -/
theorem noEffectTransfer (π : Pred) :
    ¬ ((conditions 𝔸).outer (thr 𝔸)).KeepsEffAt (conditions 𝔸).eff π :=
  Guarded.noEffectTransfer (conditions 𝔸) _ π (SC.Std.thr_precise ⟨.emp, 0⟩)

end Standard

end Ref.Guarded

end SSA.Interpreted
