module

public import Silmaril.SSA.Krishnaswami.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SafeDTotLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDTotLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules of safety with the split determined, with levels (notes/concurrent/model.md 5.7)

The rules of `Thread/SafeLaws.lean`, for the least relation `SafeDTot` of `Thread/PartsTot.lean`.
The rules hold in each mode `tot`.  The nodes `fork` and `newlock` carry their formulas, as in
`Thread/SafeDLaws.lean`.

* `safeDTF_base`, `safeDTF_stop`, `safeDTF_fork`, `safeDTF_join`, `safeDTF_detach`,
  `safeDTF_newlock`, `safeDTF_acquire`, `safeDTF_release`, `safeDTF_destroy`: one unfolding of a
  node, for any relation, if the names known support the node and its clause of `SafeDTF` holds.
* `safeDTot_base`, `safeDTot_stop`, `safeDTot_fork`, `safeDTot_join`, `safeDTot_detach`,
  `safeDTot_newlock`, `safeDTot_acquire`, `safeDTot_release`, `safeDTot_destroy`: a node is safe if
  its clause holds.
* `SafeDTF.node_map`: one unfolding of a node, from one unfolding of a node with the same action and
  other subtrees.
* `SafeDTot.weaken`: more names known, and weaker postconditions.
* `SafeDTot.conseq`: weaker postconditions.
* `SafeDTot.bind`: sequencing.  The second tree runs at the level of the first, with the lockset at
  which the first ended.  The postcondition at `stop` is the same for the two trees.
* `SafeDTF.frame`: one unfolding beside a frame.  `SafeDTot.frame`: the frame rule.  The frame is
  any part.  At `fork` the frame goes to the parent.  The part that a node gives up is the same
  beside the frame.
* `SafeDTot.dagger`: the rule for loops with a variant.  Each round goes down in a well-founded
  order, or leaves the loop.
* `SafeDTot.safeTot`: with its formulas forgotten the tree is safe in the sense of
  `Thread/Safe.lean`, in the same mode, at the same level and with the same lockset.
* `SafeDTot.safeD`: the least relation is in the greatest one of `Thread/Parts.lean`, with the
  lockset dropped.
* `Safe.safeDTot_op`: one action of the model, as a thread tree.  It is safe if its tree is safe
  with nothing shared (`Par/Safe.lean`) and, in the total mode, it has an outcome in every frame.

A child of a `fork` is safe for an empty postcondition at `ret`.  So in the rules for `bind` and for
`dagger` nothing is asked of the second tree for it.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

/-! ## One rule for each kind of node -/

section Nodes

variable {R : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- One unfolding of an action of the model. -/
theorem safeDTF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_base hs h

/-- One unfolding of `stop`. -/
theorem safeDTF_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_stop hs hm

/-- One unfolding of `fork[P, Q]`. -/
theorem safeDTF_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_fork hs hP hpc hj hn h

/-- One unfolding of `join a`. -/
theorem safeDTF_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_join hs hj hb h

/-- One unfolding of `detach a`. -/
theorem safeDTF_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_detach hs hj he h

/-- One unfolding of `newlock[R]`. -/
theorem safeDTF_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_newlock hs hP hm hj hn h

/-- One unfolding of `acquire ℓ`. -/
theorem safeDTF_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_acquire hs hh hj hb h

/-- One unfolding of `release ℓ`. -/
theorem safeDTF_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      R Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_release hs hh hj hm hj' hn h

/-- One unfolding of `destroy ℓ`. -/
theorem safeDTF_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeDTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTF_destroy hs hj h

/-- An action of the model is safe if its clause holds. -/
theorem safeDTot_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeDTot tot sem lvl Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  proof_safeDTot_base hs h

/-- `stop` is safe if its clause holds. -/
theorem safeDTot_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_stop hs hm)

/-- `fork[P, Q]` is safe if its clause holds. -/
theorem safeDTot_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      M.SafeDTot tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D)
        (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' →
        M.SafeDTot tot sem lvl Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_fork hs hP hpc hj hn h)

/-- `join a` is safe if its clause holds. -/
theorem safeDTot_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      M.SafeDTot tot sem lvl Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_join hs hj hb h)

/-- `detach a` is safe if its clause holds. -/
theorem safeDTot_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp)
    (h : M.SafeDTot tot sem lvl Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_detach hs hj he h)

/-- `newlock[R]` is safe if its clause holds. -/
theorem safeDTot_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      M.SafeDTot tot sem lvl Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_newlock hs hP hm hj hn h)

/-- `acquire ℓ` is safe if its clause holds. -/
theorem safeDTot_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      M.SafeDTot tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_acquire hs hh hj hb h)

/-- `release ℓ` is safe if its clause holds. -/
theorem safeDTot_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      M.SafeDTot tot sem lvl Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_release hs hh hj hm hj' hn h)

/-- `destroy ℓ` is safe if its clause holds. -/
theorem safeDTot_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      M.SafeDTot tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeDTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTot.fold (safeDTF_destroy hs hj h)

end Nodes

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, at its level, and, for the child of a `fork`, for the postconditions of a child, at
the level of its formula and with no lock. -/
theorem SafeDTF.node_map {R₀ : SafeRelDT 𝔸 S W Fml X} {R : SafeRelDT 𝔸 S W Fml Y}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeDTF tot sem lvl R₀ Q Sp D (Tree.node a κ) p m O)
    (hstop : p ∈ Sp O D → p ∈ Sp' O D)
    (hmain : ∀ D' r p' O', D ⊆ D' → R₀ Q Sp D' (κ r) p' m O' → R Q' Sp' D' (κ' r) p' m O')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ' r) p' (lvl Qf) ∅) :
    M.SafeDTF tot sem lvl R Q' Sp' D (Tree.node a κ') p m O :=
  SafeDTF.proof_node_map hsup hF hstop hmain hchild

/-! ## More names, and weaker postconditions -/

/-- A thread that knows more names is safe, for weaker postconditions.  A child of a `fork` keeps
its own postconditions, which do not depend on the names known. -/
theorem SafeDTot.weaken {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) (hD : D ⊆ D')
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    M.SafeDTot tot sem lvl Q' Sp' D' c p m O :=
  SafeDTot.proof_weaken hs hD hQ hSp

/-- Weaker postconditions.  A child of a `fork` keeps its own. -/
theorem SafeDTot.conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeDTot tot sem lvl Q' Sp' D c p m O :=
  SafeDTot.proof_conseq hs hQ hS

/-! ## Sequencing -/

/-- Sequencing: no run of the two trees in sequence is infinite.  The second tree is safe from
each part of the postcondition of the first, whatever names the first has shown, at the level of
the first and with the lockset at which the first ended.  The postcondition at `stop` is the same:
`stop ; d` is `stop`.  A child of a `fork` of the first tree does not return, so nothing is asked
of the second tree for it. -/
theorem SafeDTot.bind {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeDTot tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → M.SafeDTot tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeDTot tot sem lvl Q' Sp D (Tree.bind c d) p m O :=
  SafeDTot.proof_bind hd hsd hc hk

/-! ## The frame rule -/

/-- One unfolding beside a frame.  The threads of `R` beside the frame are asked to be in `R'`,
for the postconditions beside the frame.  At `fork` the frame goes to the parent; the child keeps
its part and its postconditions.  The part in the meaning of the formula of a `fork` or of a
`newlock` is the same beside the frame.  The parts that are asked to have no held cell are not
beside the frame, so nothing is asked of the frame. -/
theorem SafeDTF.frame {R R' : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hF : M.SafeDTF tot sem lvl R Q Sp D c p m O) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf' O', Join p' f pf' → R Q Sp D' c' p' m O' →
      R' (framePostT Q f) (frameStop Sp f) D' c' pf' m O')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅ →
      R' (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅) :
    M.SafeDTF tot sem lvl R' (framePostT Q f) (frameStop Sp f) D c pf m O :=
  SafeDTF.proof_frame hF hj hmain hchild

/-- The frame rule: a part that the thread does not use is left as it is.  At `fork` the frame
goes to the parent; the child keeps its part and its postconditions. -/
theorem SafeDTot.frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeDTot tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O :=
  SafeDTot.proof_frame hs hj

/-! ## Loops -/

/-- The rule for loops with a variant: the body is safe from each part of the invariant at `n`,
for the postcondition of the loop or the invariant at some `n'` below `n`.  The order is well
founded, so the loop ends: it is safe with no infinite run. -/
theorem SafeDTot.dagger {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hc : ∀ n O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J n O D →
      M.SafeDTot tot sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ J n O D) :
    M.SafeDTot tot sem lvl Q Sp D (Tree.dagger c x) p m O :=
  SafeDTot.proof_dagger hr hcs hc hsc hx hm

/-! ## The formulas forgotten, and the greatest relation -/

/-- The formulas forgotten: a tree that is safe with the split determined is safe in the sense of
`Thread/Safe.lean`, in the same mode, at the same level and with the same lockset.  The formula of
a clause of `fork` or of `newlock` is the one at the node, and the names known support it. -/
theorem SafeDTot.safeTot {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.forget c) p m O :=
  SafeDTot.proof_safeTot hs

/-- The least relation is in the greatest one of `Thread/Parts.lean`, with the lockset dropped:
a postcondition holds if it holds with some lockset. -/
theorem SafeDTot.safeD {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    M.SafeD sem (fun D => {y | ∃ O, y ∈ Q O D}) (fun D => {y | ∃ O, y ∈ Sp O D}) D c p :=
  SafeDTot.proof_safeD hs

/-! ## One action of the model -/

/-- One action of the model, as a thread tree: safe in the least relation if the tree of the
action is safe with nothing shared and, in the total mode, the action has an outcome in every
frame.  The tokens and the lockset are the same at the end. -/
theorem Safe.safeDTot_op {a : S.Act} {Q : Finset 𝔸 → Set (S.R a × W)} {D : Finset 𝔸} {h : W}
    (hs : M.Safe {emp} D (Tree.op a) h Q)
    (hnb : tot → ∀ g w, Join h g w → M.step a w ≠ some ∅)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTot tot sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thrF (Tree.op a)) ((h, τ) : Part 𝔸 W Fml) m O :=
  Safe.proof_safeDTot_op hs hnb τ Sp m O

end Machine

end SSA
