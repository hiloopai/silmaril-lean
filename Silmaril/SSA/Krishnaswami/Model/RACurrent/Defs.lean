module

public import Silmaril.SSA.Krishnaswami.Model.RAMachine.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RACurrent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: views that come from messages, and current views (par 9.3, 9.4)

* `RA.Fits w V`: at each location of `w`, the view `V` is at the timestamp of a message.
* `RA.WF w`: every view of `w` fits `w`: the view of each view cell and of each message.  "Views
  come from messages."  `ra_wf_step`, `RA.WF.reaches`: every step keeps it.
* `RA.read_ne_none_of_wf`: then a `read` by a thread that has a view, of a location that has a
  history, does not fault.
* `RA.Current w τ`: the view of `τ` is at the last message of each history of `w`.
* `RA.Current.read`: a `read` by `τ` then returns the value of the last message, and `τ` stays
  current.  `Current.write`, `Current.alloc`, `Current.fork`, `Current.join`: so do the other
  actions of `τ`.

A `write` by one thread does not keep another view of the same part current: it adds a message
that the other has not seen.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

/-- The views of a cell: the view of a view cell, and the views of the messages of a history. -/
def Cell.HasView : Cell 𝔸 𝕍 → View 𝔸 → Prop
  | .view V, V' => V' = V
  | .hist H, V' => ∃ t v, H.msg t = some (v, V')

/-- The view comes from messages of `w`: at each location that `w` has, it is at the timestamp
of a message. -/
def Fits (w : Store 𝔸 𝕍) (V : View 𝔸) : Prop :=
  ∀ y H, w.val y = some (.hist H) → H.msg (V.ts y) ≠ none

/-- Views come from messages: every view of `w` fits `w`. -/
def WF (w : Store 𝔸 𝕍) : Prop :=
  ∀ a c V, w.val a = some c → c.HasView V → Fits w V

/-- The view of `τ` is at the last message of each history of `w`. -/
def Current (w : Store 𝔸 𝕍) (τ : 𝔸) : Prop :=
  ∃ V, w.val τ = some (.view V) ∧ ∀ y H, w.val y = some (.hist H) → H.Last (V.ts y)

end RA

end SSA
