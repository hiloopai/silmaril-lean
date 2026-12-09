module

public import Silmaril.Raw.SSA.Isotope.Morphism.SSAIter.Region
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs

/-! # Raw run semantics of the native region compiler's emitters

`RunEmit instr emit E`: under the raw LetIter interpreter `runTm instr`, an
emitted jump `emit i a` runs its payload `a` and then returns the value
`E i v`. `E` is a total function of the label index, so it can be compared
with the native interaction semantics `Interaction.region`, whose transfers
carry `Nat` labels.
-/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive)
open LambdaSSA.Acyclic.FlatLetCase (runTm)

variable {F : Type → Type} {Φ α : Type}

/-- The value of a CFG-local jump: internal labels continue on the right,
outward labels exit on the left (the inner emitter `emitCFG`). -/
def cfgValue (blocks : Nat) (l : Nat) (v : Silmaril.Isotope.Value α) : Silmaril.Isotope.Value α :=
  if l < blocks then .inr (LambdaSSA.Region.packedExitValue l v)
  else .inl (LambdaSSA.Region.packedExitValue (l - blocks) v)

/-- Value semantics of an emitter under the raw LetIter interpreter. -/
def RunEmit (instr : Primitive F Φ α) {labels : Nat}
    (emit : {n : Nat} → Fin labels → LetIter.LocallyNameless.Tm Empty Φ n → LetIter.LocallyNameless.Tm Empty Φ n)
    (E : Nat → Silmaril.Isotope.Value α → Silmaril.Isotope.Value α) : Prop :=
  ∀ {n : Nat} (env : Env α) (i : Fin labels) (a : LetIter.LocallyNameless.Tm Empty Φ n),
    runTm instr env (emit i a) = runTm instr env a >>= fun v => pure (E i.val v)

end Silmaril.Isotope.Morphism.SSAIter
