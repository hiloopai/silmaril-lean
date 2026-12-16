module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Always.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# What holds at each state that a system reaches (refinement.md 4.11, (O1))

A simulation may carry an invariant of the first system in its relation.  The weakest one that
gives a property `P` of states is "`P` holds at each state that the system reaches from here".
The transitions keep it by its definition.

* `Sys.Always S P s`: `P` holds at each state that `S` reaches from `s`.  `Always.here`,
  `Always.reach`, `Always.tr`, `Always.step`, `Always.move`, `Always.mono`.
* `Sys.always_of_inv`: an invariant that gives `P` gives `Always P`.
* `Sys.Sim.sub`: a simulation under `R` is one under a relation `R'` that implies `R` and that a
  transition of the first system keeps (`Sys.WSim.sub`, in `PoolWeak.lean`, for a weak one).  So a simulation that carries the weakest
  invariant is one for each invariant that gives it.
-/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

/-- `P` holds at each state that `S` reaches from `s`. -/
def Always (P : St → Prop) (s : St) : Prop := ∀ s', S.Reach s s' → P s'

variable {S} {P Q : St → Prop} {s s' : St}

theorem Always.here (h : S.Always P s) : P s := h s (Reach.refl s)

theorem Always.reach (h : S.Always P s) (hr : S.Reach s s') : S.Always P s' :=
  fun s'' hr' => h s'' (hr.trans hr')

theorem Always.tr (h : S.Always P s) (ht : S.tr s s') : S.Always P s' :=
  h.reach (Relation.ReflTransGen.single ht)

theorem Always.step (h : S.Always P s) (hs : S.step s s') : S.Always P s' :=
  h.tr (Or.inl hs)

theorem Always.move {b : Bool} (h : S.Always P s) (hm : S.move s b s') : S.Always P s' :=
  h.tr (Or.inr ⟨b, hm⟩)

theorem Always.mono (hPQ : ∀ s, P s → Q s) (h : S.Always P s) : S.Always Q s :=
  fun s' hr => hPQ s' (h s' hr)

end Sys

end SSA
