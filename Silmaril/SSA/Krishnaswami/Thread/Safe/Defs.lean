module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Sig.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Mathlib.SetTheory.Ordinal.Family

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Safe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Safety of a thread with ids (lab-assertions-threads.md §3, §9)

A thread tree is a tree over `thrSig 𝔸 S`.  Its thread nodes are not actions of the model.  A thread
is safe with a part: a part of the state of the model, and tokens.

* `ActStep a w B b w'`: the action `a` has a step from `w` with the result `b`, to `w'`, with the private
  names `B`.
* `SafeTF tot sem lvl R`: one unfolding, a clause for each kind of node.  `sem` is the meaning of the
  formulas and `lvl` their level.  `tot` is the mode: if it holds, the clauses also ask that the tree is
  not `⊥`, that an action of the model has an outcome, and that the levels are respected.
* A thread has a level `m`, which is fixed, and a lockset `O`: the levels of the locks that it holds.
  `Below n m O`: `n` is below `m` and below every level of `O`.  A thread may wait only for a lock or a
  thread whose level is below.  A postcondition depends on the lockset at the end.
* `SafeT tot sem lvl Q Sp D c p m O`: the greatest relation with the clauses.  The thread tree `c` is safe
  with the part `p`, knowing the names `D`, for the postcondition `Q` at `ret` and `Sp` at `stop`.
* `SafeTO tot sem lvl α`: the stages of the least relation with the clauses, for the ordinals `α`.
  `SafeTot tot sem lvl`: their union, the least relation.  `SafeTot.fold`, `SafeTot.unfold`,
  `SafeTot.induction`.
* `Stages tot sem lvl Sf lt`: a family of relations, each of which unfolds into one that is below.
  `stages_safeT`, `stages_safeTO`.  The world of `Thread/World.lean` is over such a family.
* `SafeT.mono`, `SafeTO.mono`, `SafeTot.mono`: a thread that knows more names is safe.

At an action of the model the clause is that of `Par/Safe.lean` with nothing shared.  The tokens
are not in the state of the model.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- `n` is below the level `m` of the thread, and below every level of its lockset. -/
def Below (n : ℕ) (m : WithTop ℕ) (O : Finset ℕ) : Prop := (n : WithTop ℕ) < m ∧ ∀ n' ∈ O, n < n'

section Posts

variable {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} {Fml : Type u} {X : Type u}

/-- The part has no cell that is held. -/
def NoHeld (p : Part 𝔸 W Fml) : Prop := ∀ ℓ c, p.2.2.1.val ℓ = some c → c.held = false

/-- A postcondition at `ret`: it depends on the lockset and on the names known. -/
abbrev PostT (𝔸 W Fml X : Type u) [DecidableEq 𝔸] : Type u :=
  Finset ℕ → Finset 𝔸 → Set (X × Part 𝔸 W Fml)

/-- A postcondition at `stop`. -/
abbrev PostP (𝔸 W Fml : Type u) [DecidableEq 𝔸] : Type u := Finset ℕ → Finset 𝔸 → Set (Part 𝔸 W Fml)

/-- A postcondition grows with the names known. -/
def MonoD {α : Type u} (Q : Finset ℕ → Finset 𝔸 → Set α) : Prop := ∀ O, Monotone (Q O)

/-- The postcondition of a child at `stop`: a part of its formula, and in the total mode no lock. -/
def stopPost (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qf : Fml) : PostP 𝔸 W Fml :=
  fun O _ => {q | q ∈ sem Qf ∧ (tot → O = ∅)}

/-- The postcondition of the main thread: `𝒬`, and in the total mode no lock. -/
def retPost (tot : Prop) (𝒬 : Set (X × Part 𝔸 W Fml)) : PostT 𝔸 W Fml X :=
  fun O _ => {y | y ∈ 𝒬 ∧ (tot → O = ∅)}

omit [DecidableEq 𝔸] in
theorem monoD_const {α : Type u} (Q : Finset ℕ → Set α) : MonoD (𝔸 := 𝔸) fun O _ => Q O :=
  fun _ => monotone_const

theorem monoD_stopPost (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qf : Fml) :
    MonoD (stopPost tot sem Qf) := fun _ => monotone_const

theorem monoD_retPost (tot : Prop) (𝒬 : Set (X × Part 𝔸 W Fml)) : MonoD (retPost tot 𝒬) :=
  fun _ => monotone_const

end Posts

/-- The type of a relation of safety. -/
abbrev SafeRel (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) [DecidableEq 𝔸] : Type u :=
  PostT 𝔸 W Fml X → PostP 𝔸 W Fml → Finset 𝔸 → Tree (thrSig 𝔸 S).R X → Part 𝔸 W Fml → WithTop ℕ →
    Finset ℕ → Prop

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) (tot : Prop) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  (lvl : Fml → ℕ) {X : Type u} [Nominal 𝔸 X]

/-- A step of the action `a` from `w`: the result `b`, the state `w'`, the private names `B`. -/
def ActStep (a : S.Act) (w : W) (B : Finset 𝔸) (b : S.Ret a.kind) (w' : W) : Prop :=
  ∃ O, M.step a w = some O ∧ Res.mk B (b, w') ∈ O ∧ B ⊆ supp (b, w') ∧ Disjoint B (supp w)

/-- One unfolding of safety: a clause for each kind of node. -/
structure SafeTF (R : SafeRel 𝔸 S W Fml X) (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml)
    (D : Finset 𝔸) (c : Tree (thrSig 𝔸 S).R X) (p : Part 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    Prop where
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
  /-- `fork`: a formula and a split of the part.  The child is safe with one side, for the
  formula at `stop`, at the level of the formula and with no lock; the parent with the other side
  and the handle. -/
  fork : ∀ κ, c = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ → ∃ (Qf : Fml) (pc pp : Part 𝔸 W Fml),
    supp Qf ⊆ D ∧ Join pc pp p ∧ (tot → NoHeld pc) ∧ ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O
  /-- `join a`: the part has the handle, and its level is below; the rest goes on with any part of
  the formula -/
  join : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .join, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧ (tot → Below (lvl Qf) m O) ∧
      ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O
  /-- `detach a`: the part has the handle, and the formula has only the empty part -/
  detach : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .detach, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧ (∀ pq ∈ sem Qf, pq = emp) ∧ R Q Sp D (κ PUnit.unit) p₀ m O
  /-- `newlock`: a formula, and a part of it; the rest goes on with the whole cell -/
  newlock : ∀ κ, c = Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ →
    ∃ (Rf : Fml) (pR p₀ : Part 𝔸 W Fml), supp Rf ⊆ D ∧ pR ∈ sem Rf ∧ Join pR p₀ p ∧
      (tot → NoHeld pR) ∧
      ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' → R Q Sp (insert ℓ D) (κ ℓ) p' m O
  /-- `acquire ℓ`: the part has a cell that is not held, and its level is below; it goes on with the
  cell held, any part of the formula, and the level in the lockset -/
  acquire : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      (tot → Below (lvl cl.fml) m O) ∧
      ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)
  /-- `release ℓ`: the part has a held cell, and a part of the formula; the rest goes on with
  the cell not held, and without the level in the lockset -/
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

/-- The greatest relation with the clauses.  The thread tree `c` is safe with the part `p`, knowing `D`,
for `Q` at `ret` and `Sp` at `stop`, at the level `m` and with the lockset `O`. -/
def SafeT : SafeRel 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ R : SafeRel 𝔸 S W Fml X, R Q Sp D c p m O ∧
    ∀ Q Sp D c p m O, R Q Sp D c p m O → M.SafeTF tot sem lvl R Q Sp D c p m O

/-- The stages of the least relation with the clauses. -/
def SafeTO (α : Ordinal.{u}) : SafeRel 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ β, ∃ _ : β < α, M.SafeTF tot sem lvl (SafeTO β) Q Sp D c p m O
termination_by α

/-- The least relation with the clauses: safety in which no run is infinite. -/
def SafeTot : SafeRel 𝔸 S W Fml X := fun Q Sp D c p m O =>
  ∃ α, M.SafeTO tot sem lvl α Q Sp D c p m O

/-- A family of relations of safety, each of which unfolds into one that is below. -/
structure Stages {ρ : Type*} (Sf : ρ → SafeRel 𝔸 S W Fml X) (lt : ρ → ρ → Prop) : Prop where
  /-- one unfolding -/
  unfold : ∀ r Q Sp D c p m O, Sf r Q Sp D c p m O →
    ∃ r', lt r' r ∧ M.SafeTF tot sem lvl (Sf r') Q Sp D c p m O
  /-- a thread that knows more names is safe -/
  mono : ∀ r Q Sp D D' c p m O, MonoD Q → MonoD Sp → Sf r Q Sp D c p m O → D ⊆ D' →
    Sf r Q Sp D' c p m O

end Machine

end SSA
