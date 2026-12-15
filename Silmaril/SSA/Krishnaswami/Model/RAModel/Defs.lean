module

public import Silmaril.SSA.Krishnaswami.Model.RACurrent.Thms
public import Silmaril.SSA.Krishnaswami.Par.Sub.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: the model on well-formed stores (lab-assertions-par.md 9.4)

"Views come from messages" (`RA.WF`) is a property of a whole state: the views of one part are
at messages of the histories of another.  Here it is put in the states (`Par/Sub.lean`).

* `RA.wfInv`: the well-formed stores.  A part of one is one (`WF.down`), and a permutation of
  one is one (`WF.smul`).
* `RA.WStore`: the well-formed stores, as a nominal separation algebra.  `h · g` is defined when
  the union is well formed: the views of each part fit the histories of the other.
* `raW`: the release/acquire machine on them.  `raW_equivariant`, `raW_localAct` (I9), `raWSched`,
  `RA.WStore.w1` (W1), `raW_not_blocked` (I0).
* `raW_read_ne_none`: a `read` by a thread with a view, of a location with a history, does not
  fault.  `raW_par`: the rule of `par`.

`RA.SC w τ σ`: the store `w` is the view cell of `τ` and histories, the view is at the last
message of each, and the values of the last messages are the heap `σ`.

* `raW_triple_read`, `raW_triple_write`, `raW_triple_cas`, `raW_triple_alloc`: at such a store the
  actions have the triples of a heap.  Threads on separate parts are sequentially consistent.
* `raW_triple_sync`: `join(λ, τ)`, from a store that is `σ₁` for `τ` beside one that is `σ₂` for `λ`,
  gives a store that is both heaps for `λ`.  That the parts fit is what the join of two
  well-formed stores says.
* `raW_triple_unsync`: `fork(λ)`, from a store that is `σ₁ ⊎ σ₂` for `λ`, gives a new view name `n` and a
  store that is `σ₁` for `n` beside one that is `σ₂` for `λ`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

/-! ## The heap that a store is, at a view -/

/-- The heap with `o` at `x`. -/
def upd (σ : 𝔸 → Option 𝕍) (x : 𝔸) (o : Option 𝕍) : 𝔸 → Option 𝕍 :=
  fun y => if y = x then o else σ y

/-- The union of two heaps. -/
def hunion (σ₁ σ₂ : 𝔸 → Option 𝕍) : 𝔸 → Option 𝕍 := fun y => (σ₁ y).or (σ₂ y)

/-- The store `w` is the heap `σ`, as the view of `τ` sees it: `w` is the view cell of `τ` and a
history for each location of `σ`; the view is at the last message of each history, and the
value of that message is the value of `σ`. -/
def SC (w : Store 𝔸 𝕍) (τ : 𝔸) (σ : 𝔸 → Option 𝕍) : Prop :=
  ∃ V, w.val τ = some (.view V) ∧ σ τ = none ∧ ∀ y, y ≠ τ →
    (σ y = none ∧ w.val y = none) ∨
    ∃ v H Vm, σ y = some v ∧ w.val y = some (.hist H) ∧ H.Last (V.ts y) ∧
      H.msg (V.ts y) = some (v, Vm)

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸]

/-! ## Heaps and their supports -/

namespace RA

/-! ## The cells of a store at some names -/

open Classical in
/-- The cells of a store at the names in `p`. -/
noncomputable def _root_.SSA.RA.Store.filter (w : Store 𝔸 𝕍) (p : 𝔸 → Prop) : Store 𝔸 𝕍 :=
  ⟨fun a => if p a then w.val a else none, by
    obtain ⟨s, hs⟩ := w.fin
    refine ⟨s, fun a ha => hs a fun e => ha ?_⟩
    simp only [e, ite_self]⟩

end RA

end SSA
