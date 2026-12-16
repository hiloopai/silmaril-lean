module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PartsTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety with the split determined, with levels (notes/concurrent/model.md 5.7)

Safety of a thread tree with formulas, as `Thread/Parts.lean` has it, with the level of the thread
and its lockset, and in a mode.  This is the notion of the notes: the clauses of `SafeTF`, but for
`fork` and `newlock`, where the formula is that of the node, it is precise, and the split is the only
one.

* `SafeDTF tot sem lvl R`: one unfolding, a clause for each kind of node.  If `tot` holds the clauses
  also ask that the tree is not `⊥`, that an action of the model has an outcome, that the levels are
  respected, and that a held cell does not move.
* `SafeDTO tot sem lvl α`: the stages of the least relation with the clauses.
* `SafeDTot tot sem lvl Q Sp D c p m O`: the least relation.  The thread tree `c` is safe with the
  part `p`, with no infinite run, knowing `D`, for `Q` at `ret` and `Sp` at `stop`, at the level `m`
  and with the lockset `O`.  `SafeDTot.fold`, `SafeDTot.unfold`, `SafeDTot.induction`.

A postcondition depends on the lockset at the end and on the names known, as in
`Thread/Safe.lean`.  The laws are in `Thread/SafeDTotLaws.lean` and `Thread/SafeDTotNames.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- The type of a relation of safety with the split determined, with levels. -/
abbrev SafeRelDT (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) [DecidableEq 𝔸] : Type u :=
  PostT 𝔸 W Fml X → PostP 𝔸 W Fml → Finset 𝔸 → Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml →
    WithTop ℕ → Finset ℕ → Prop

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) (tot : Prop) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  (lvl : Fml → ℕ) {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of safety with the split determined and with levels: a clause for each kind of
node. -/
structure SafeDTF (R : SafeRelDT 𝔸 S W Fml X) (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml)
    (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (m : WithTop ℕ)
    (O : Finset ℕ) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- in the total mode the tree is not `⊥` -/
  bot : c = ⊥ → ¬ tot
  /-- at `ret x`, the part is in the postcondition -/
  ret : ∀ x, c = Tree.ret x → (x, p) ∈ Q O D
  /-- at `stop`, the part is in the second postcondition -/
  stop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → p ∈ Sp O D
  /-- an action of the model: it does not fault from the part and a frame, and each step keeps
  the frame; in the total mode it has an outcome -/
  base : ∀ (k : S.Kind) (v : S.Arg k) κ, c = Tree.node ⟨.inl k, v⟩ κ → ∀ g w, Join p.1 g w →
    M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O
  /-- `fork[P, Q]`: `P` is precise, and the part has a sub-part in its meaning, which in the total
  mode has no held cell.  The child is safe with it, for `Q` at `stop`, at the level of `Q` and
  with no lock; the parent with the other side and the handle. -/
  fork : ∀ (P Qf : Fml) κ, c = Tree.node ⟨.inr .fork, (P, Qf)⟩ κ →
    Precise sem P ∧ ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p ∧ (tot → NoHeld pc) ∧
      ∀ a ∉ D,
        R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf)
          ∅ ∧
        ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O
  /-- `join a`: the part has the handle, and its level is below; the rest goes on with any part of
  the formula -/
  join : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .join, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧ (tot → Below (lvl Qf) m O) ∧
      ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O
  /-- `detach a`: the part has the handle, and the formula has only the empty part -/
  detach : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .detach, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧ (∀ pq ∈ sem Qf, pq = emp) ∧ R Q Sp D (κ PUnit.unit) p₀ m O
  /-- `newlock[R]`: `R` is precise, and the part has a sub-part in its meaning, which in the total
  mode has no held cell; the rest goes on with the whole cell -/
  newlock : ∀ (Rf : Fml) κ, c = Tree.node ⟨.inr .newlock, Rf⟩ κ →
    Precise sem Rf ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem Rf ∧ Join pR p₀ p ∧ (tot → NoHeld pR) ∧
      ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
        R Q Sp (insert ℓ D) (κ ℓ) p' m O
  /-- `acquire ℓ`: the part has a cell that is not held, and its level is below; it goes on with the
  cell held, any part of the formula, and the level in the lockset -/
  acquire : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      (tot → Below (lvl cl.fml) m O) ∧
      ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)
  /-- `release ℓ`: the part has a held cell, and a part of the formula, which in the total mode
  has no held cell; the rest goes on with the cell not held, and without the level in the
  lockset -/
  release : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧ Join p₀ (cell W ℓ cl) p ∧
      pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧ (tot → NoHeld pR) ∧
      ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
        R Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))
  /-- `destroy ℓ`: the part has the whole cell, not held; the rest goes on with any part of the
  formula -/
  destroy : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
    ∃ (Rf : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false Rf)) p ∧
      ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O

/-- The stages of the least relation with the clauses. -/
def SafeDTO (α : Ordinal.{u}) : SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ β, ∃ _ : β < α, M.SafeDTF tot sem lvl (SafeDTO β) Q Sp D c p m O
termination_by α

/-- The least relation with the clauses: safety with the split determined in which no run is
infinite. -/
def SafeDTot : SafeRelDT 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ α, M.SafeDTO tot sem lvl α Q Sp D c p m O

end Machine

end SSA
