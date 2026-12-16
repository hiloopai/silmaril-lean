module

public import Silmaril.SSA.Krishnaswami.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Support.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom

/-! ## The tree that returns a value

The names of a value and the supports of `ret`, for any signature of actions.  No machine is
named. -/

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- A support of `x` supports `ret x`. -/
theorem ret_supported {s : Finset 𝔸} {x : X} (h : supp x ⊆ s) :
    Supports (↑s : Set 𝔸) (Tree.ret x : Tree S.R X) := fun π hπ => by
  rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (h ha))]

/-- What supports `ret x` has the names of `x`. -/
theorem supported_ret_subset {D : Finset 𝔸} {x : X}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) : supp x ⊆ D :=
  supp_subset fun π hπ => Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))

end Machine

end SSA
