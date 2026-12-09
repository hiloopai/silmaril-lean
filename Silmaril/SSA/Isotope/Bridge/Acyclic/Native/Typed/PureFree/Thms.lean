module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.PureFree.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Typed.PureFree

/-! # A pure-free outward ΛSSA pair at an `empty` input

- `twice_join`: the written `twice` region is a one-block CFG.
- `not_structural`: the input context is not structural, so the existing
  `Endpoint.valid_iff_compiled` does not apply to it.
- `valid`: the existing `Endpoint.Valid` holds between `once` and `twice`,
  through `Code.endpoint_valid_iff`: their compiled terms are repaired-equal
  (`abortEquiv`) at the `empty` slot.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample

open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)
open scoped LetCase.Structural.Finite

theorem none_pure : ∀ f : VOp, ¬ IsPure (false : Bool) f := none_pure_proof

theorem twice_join : ∃ (e : Region VOp) (b : Fin 1 → Region VOp), twiceE.region = .cfg e 1 b :=
  twice_join_proof

theorem not_structural : ¬ LetCase.Structural.Finite.StructuralContext emptyIn := not_structural_proof

theorem abortEquiv : AbortEquiv (false : Bool) Γ₀ emptyIn onceTm twiceTm .unit := abortEquiv_proof

theorem valid : onceE.Valid twiceE := valid_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample
