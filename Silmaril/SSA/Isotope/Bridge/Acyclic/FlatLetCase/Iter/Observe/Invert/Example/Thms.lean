module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs

/-! # Regression: inversion separates the parity states of a polling loop

`flipK` polls with state `Bool`: an `inl` reply continues with the negated
state, and an `inr` reply exits with the current state. From `true` and
`false` the first requests agree, and after an `inl` reply the states are
exchanged, so no finite unfolding tells them apart. After an `inr` reply
the exits differ, so by `oneStep_inversion` the two loops do not have equal
outcomes (`flip_states_differ`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InvertExample

open RunExample (PollOp)
open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent)

/-- Every step polls with `()`. -/
def pollReq (_ : Bool) : CCall Unit PollOp := ⟨.poll, ()⟩

/-- `inl` continues with the negated state; `inr` exits with the state. -/
def flipK (x : Bool) (e : CEvent Unit PollOp) : Bool ⊕ Bool :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr (!x)
  | .inr _ => .inl x

theorem flip_states_differ :
    (Silmaril.Elgot.iter (oneStep pollReq flipK) true).outcomes ≠
      (Silmaril.Elgot.iter (oneStep pollReq flipK) false).outcomes := by
  intro h
  rcases (oneStep_inversion h).2 (Sum.inr ()) with ⟨b, h₁, h₂⟩ | ⟨t, t', h₁, -, -⟩
  · have e₁ : (Sum.inl true : Bool ⊕ Bool) = .inl b := h₁
    have e₂ : (Sum.inl false : Bool ⊕ Bool) = .inl b := h₂
    exact Bool.noConfusion ((Sum.inl.inj e₁).trans (Sum.inl.inj e₂).symm)
  · cases (show (Sum.inl true : Bool ⊕ Bool) = .inr t from h₁)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InvertExample
