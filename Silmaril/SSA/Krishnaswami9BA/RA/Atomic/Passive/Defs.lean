module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Passive.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# A machine beside a component that no step reads (notes/concurrent/ra/cas.md 9)

Nothing here is about weak memory.  The algebra of states of a model is the one place where the
development of safety has a parameter for what an instance brings.  An instance that has tokens of
its own, as the cells of the atomic locations, takes for its states the pairs of a state of its
machine and of its tokens, and for its machine the machine beside the tokens.

* `Machine.passive M C`: the machine `M` on the states `W × C`.  A step acts on the first
  component as `M` does and leaves the second as it was.
* `Machine.ActStep.passive`, `Machine.ActStep.of_passive`: a step of `M` is a step beside any `c`
  that its new names avoid; a step beside `c` is a step of `M`, and `c` is as it was.
* `Machine.passive_equivariant`, `passive_noInvent`, `passive_not_blocked`, `passive_localAct`: the
  machine beside `C` is equivariant, invents no name, has no action that blocks, and has an action
  local, when `M` does.  Locality asks (W1) of `C`.
* `passive_viewGrows`: at views, the machine beside `C` does not lower the view when `M` does not.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

universe u

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W C : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]

/-- The outcomes beside the component `c`: those of `O`, with `c` put beside the state.  The
representative is taken with its private names away from `c`. -/
def besideOut {A : Type u} [Nominal 𝔸 A] (c : C) (O : Set (Res 𝔸 (A × W))) :
    Set (Res 𝔸 (A × W × C)) :=
  {o | ∃ B b w', Res.mk B (b, w') ∈ O ∧ Disjoint B (supp c) ∧ o = Res.mk B (b, (w', c))}

/-- The machine `M` beside a second component of the state, which no step reads or changes. -/
def passive (M : Machine 𝔸 S W) (C : Type u) [NomSepAlg 𝔸 C] : Machine 𝔸 S (W × C) where
  step a w := (M.step a w.1).map (besideOut w.2)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem passive_step (M : Machine 𝔸 S W) (a : S.Act) (w : W × C) :
    (M.passive C).step a w = (M.step a w.1).map (besideOut w.2) :=
  rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The machine beside `C` faults where `M` does. -/
theorem passive_step_eq_none (M : Machine 𝔸 S W) (a : S.Act) (w : W × C) :
    (M.passive C).step a w = none ↔ M.step a w.1 = none :=
  Option.map_eq_none_iff

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem passive_step_ne_none (M : Machine 𝔸 S W) (a : S.Act) (w : W × C) :
    (M.passive C).step a w ≠ none ↔ M.step a w.1 ≠ none :=
  not_congr (passive_step_eq_none M a w)

end Machine

end SSA
