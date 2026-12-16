module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# RA-safety at a view, with levels (notes/concurrent/ra/model.md R6, the total mode)

RA-safety of a thread tree as `RA/Safe.lean` has it, with the level of the thread and its lockset,
and in a mode: the clauses of `Machine.SafeDTF` (`Thread/PartsTot.lean`) with a view.

* `RPostQT`, `RPostST`: postconditions that depend on the lockset and on the names known.
* `stopPostT tot semR Q`: the postcondition at `stop` of a child, in the total mode with no lock.
* `RSafeDTF MR tot semR lvl R`: one unfolding.  `RSafeDTO`: the stages of the least relation.
* `RSafeDTot MR tot semR lvl Q Sp D V c p m O`: the least relation.  `RSafeDTot.unfold`, `fold`,
  `induction`; `rSafeDTot_ret`.

(RA-C) for it is in `RA/ConsTot.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A postcondition at `ret`: it depends on the lockset and on the names known. -/
abbrev RPostQT (𝔸 : Type) (Mem Fml X : Type) : Type :=
  Finset ℕ → Finset 𝔸 → Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)

/-- A postcondition at `stop`. -/
abbrev RPostST (𝔸 : Type) (Mem Fml : Type) : Type :=
  Finset ℕ → Finset 𝔸 → Set (RA.View 𝔸 × Part 𝔸 Mem Fml)

/-- The postcondition at `stop` of a child with the handle formula `Q`: the part is in the meaning
of `Q` at the view at which the child stops, and in the total mode it holds no lock. -/
def stopPostT {Mem Fml : Type} (tot : Prop) (semR : RSem 𝔸 Mem Fml) (Q : Fml) :
    RPostST 𝔸 Mem Fml :=
  fun O _ => {y | y.2 ∈ semR Q y.1 ∧ (tot → O = ∅)}

/-- The type of a relation of RA-safety with levels. -/
abbrev RSafeRelT (𝔸 : Type) (S : ActSig.{0}) (Mem Fml X : Type) [DecidableEq 𝔸] : Type :=
  RPostQT 𝔸 Mem Fml X → RPostST 𝔸 Mem Fml → Finset 𝔸 → RA.View 𝔸 →
    Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 Mem Fml → WithTop ℕ → Finset ℕ → Prop

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) (tot : Prop) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) (lvl : Fml → ℕ) {X : Type} [Nominal 𝔸 X]

/-- One unfolding of RA-safety with levels: a clause for each kind of node.  They are the clauses of
`Machine.SafeDTF` with a view; if `tot` holds they also ask that the tree is not `⊥`, that an action
has an outcome, that the levels are respected, and that a held cell does not move.  An action is run at the view and returns the new view.  The child
of a `fork` starts at the view of its parent.  `join`, `acquire` and `destroy` take a part of the
formula at any view, and go on at the join of the two views.  `newlock` and `release` give up a part
of the formula at the view of the thread. -/
structure RSafeDTF (R : RSafeRelT 𝔸 S Mem Fml X) (Q : RPostQT 𝔸 Mem Fml X)
    (Sp : RPostST 𝔸 Mem Fml) (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 Mem Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the names known have the names of the view -/
  view : supp (𝔸 := 𝔸) V ⊆ D
  /-- in the total mode the tree is not `⊥` -/
  bot : c = ⊥ → ¬ tot
  /-- at `ret x`, the result, the view and the part are in the postcondition -/
  ret : ∀ x, c = Tree.ret x → (x, V, p) ∈ Q O D
  /-- at `stop`, the view and the part are in the second postcondition -/
  stop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → (V, p) ∈ Sp O D
  /-- an action of the model, at the view: it does not fault from the part and a frame, and each
  step keeps the frame and gives the new view -/
  base : ∀ (k : S.Kind) (v : S.Arg k) κ, c = Tree.node ⟨.inl k, v⟩ κ → ∀ g w, Join p.1 g w →
    MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) w ≠ none ∧
      (tot → MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) w ≠ some ∅) ∧
      ∀ B b V' w', MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) w B (b, V') w' → Disjoint B D →
        ∃ p', Join p' g w' ∧
          R Q Sp (D ∪ supp w ∪ supp (((b, V'), w') : (S.Ret k × RA.View 𝔸) × Mem)) V' (κ b)
            (p', p.2) m O
  /-- `fork[P, Q]`: `P` is precise, and the part has a sub-part in its meaning at the view.  The child
  is safe at the view with it, for `Q` at `stop`, at the view at which it stops; the parent with the
  other side and the handle. -/
  fork : ∀ (P Qf : Fml) κ, c = Tree.node ⟨.inr .fork, (P, Qf)⟩ κ →
    RPrecise semR P ∧ ∃ pc pp : Part 𝔸 Mem Fml, pc ∈ semR P V ∧ Join pc pp p ∧
      (tot → NoHeld pc) ∧ ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPostT tot semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc
        (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' → R Q Sp (insert a D) V (κ (Sum.inl a)) pp' m O
  /-- `join a`: the part has the handle; the rest goes on with any part of the formula at any view,
  at the join of the views -/
  join : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .join, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 Mem Fml),
    Join p₀ (hdl Mem a Qf) p ∧ (tot → Below (lvl Qf) m O) ∧
      ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
        R Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p' m O
  /-- `detach a`: the part has the handle, and the formula has only the empty part, at each view -/
  detach : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .detach, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 Mem Fml),
    Join p₀ (hdl Mem a Qf) p ∧ (∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp) ∧
      R Q Sp D V (κ PUnit.unit) p₀ m O
  /-- `newlock[R]`: `R` is precise, and the part has a sub-part in its meaning at the view; the rest
  goes on with the whole cell, at the view -/
  newlock : ∀ (Rf : Fml) κ, c = Tree.node ⟨.inr .newlock, Rf⟩ κ →
    RPrecise semR Rf ∧ ∃ pR p₀ : Part 𝔸 Mem Fml, pR ∈ semR Rf V ∧ Join pR p₀ p ∧
      (tot → NoHeld pR) ∧
      ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
        R Q Sp (insert ℓ D) V (κ ℓ) p' m O
  /-- `acquire ℓ`: the part has a cell that is not held; it goes on with the cell held and any
  part of the formula at any view, at the join of the views -/
  acquire : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 Mem Fml), cl.held = false ∧ Join p₀ (cell Mem ℓ cl) p ∧
      (tot → Below (lvl cl.fml) m O) ∧
      ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
        Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
          R Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)
  /-- `release ℓ`: the part has a held cell, whose formula is precise, and a part of the formula at
  the view; the rest goes on with the cell not held, at the view -/
  release : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 Mem Fml), cl.held = true ∧ RPrecise semR cl.fml ∧
      Join p₀ (cell Mem ℓ cl) p ∧
      pR ∈ semR cl.fml V ∧ Join pR p₁ p₀ ∧ (tot → NoHeld pR) ∧
      ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' →
        R Q Sp D V (κ PUnit.unit) p' m (O.erase (lvl cl.fml))
  /-- `destroy ℓ`: the part has the whole cell, not held; the rest goes on with any part of the
  formula at any view, at the join of the views -/
  destroy : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
    ∃ (Rf : Fml) (p₀ : Part 𝔸 Mem Fml), Join p₀ (cell Mem ℓ (LCell.full false Rf)) p ∧
      ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
        R Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p' m O

/-- The stages of the least relation with the clauses. -/
def RSafeDTO (α : Ordinal.{0}) : RSafeRelT 𝔸 S Mem Fml X := fun Q Sp D V c p m O =>
  ∃ β, ∃ _ : β < α, RSafeDTF MR tot semR lvl (RSafeDTO β) Q Sp D V c p m O
termination_by α

/-- **RA-safety, with levels.**  The least relation with the clauses: RA-safety in which no run is
infinite. -/
def RSafeDTot : RSafeRelT 𝔸 S Mem Fml X := fun Q Sp D V c p m O =>
  ∃ α, RSafeDTO MR tot semR lvl α Q Sp D V c p m O

end RAV

end SSA
