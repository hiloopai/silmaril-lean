module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example

/-! # Proofs: polling up to twice per iteration in one flat block -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample

open RunExample (PollOp)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "Un" => (Ty.unit : Ty Unit)

theorem two_code : two.code = twoBlock := rfl

theorem two_not_oneRequest : oneRequestBlock two.code = false := rfl

theorem two_oneRequest : two.OneRequest := by
  intro s hs
  simp only [two, SegChain.segs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rfl

theorem one_oneRequest : one.OneRequest := by
  intro s hs
  simp only [one, SegChain.segs, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  rfl

theorem splitTwo_oneRequest (j : Fin 2) : oneRequestBlock (splitTwo.block j) = true := by
  fin_cases j <;> rfl

theorem exit_nonempty : Nonempty (CVal Unit PollOp (packedExitType (List.ofFn exitTy))) := ⟨.inl ()⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample
