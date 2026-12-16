module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Parts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Nodes with their formulas, and safety with the split determined (lab-assertions-monad.md 4.2)

In the model on pools the part that a node gives up is determined.  So `fork` carries the formula
`P` of the part of the child and the formula `Q` of its handle, and `newlock` carries the formula `R`
of the lock.  `P` and `R` are precise.

* `ThrKind.ArgF 𝔸 Fml`: the argument of a thread node with its formulas.  `fork` has `(P, Q)`, and
  `newlock` has `R`.
* `thrSigF 𝔸 Fml S`: the signature of thread trees with formulas.  It has the kinds and the results
  of `thrSig 𝔸 S`.
* `Tree.forget`: the tree with its formulas forgotten, a tree over `thrSig 𝔸 S`.  `forget_ret`,
  `forget_bot`, `forget_node`, `forget_eq_ret`, `forget_eq_node`, `smul_forget`, `forget_supports`.
* `Precise sem P`: no part has two sub-parts in the meaning of `P`.
* `SafeDF sem R`: one unfolding of safety, a clause for each kind of node.  The clauses are those of
  `SafeTF` outside the total mode, but for `fork` and `newlock`: the formula is that of the node, it
  is precise, and the split is the only one.
* `SafeD sem Q Sp D c p`: the greatest relation with the clauses.  A postcondition depends on the
  names known.  `SafeD.unfold`, `SafeD.fold`.
* `SafeD.weaken`: more names known, and weaker postconditions.
* `SafeD.safeT`: a tree that is safe with the split determined is safe, with its formulas
  forgotten, in the sense of `Thread/Safe.lean` outside the total mode.

There is no level and no lockset here: the total mode is not in this model.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## The signature -/

section Sig

variable (𝔸 : Type u) [DecidableEq 𝔸] (Fml : Type u) [Nominal 𝔸 Fml]

/-- The argument of a thread node with its formulas.  `fork` has the formula of the part of the
child and the formula of its handle.  `newlock` has the formula of the lock. -/
def ThrKind.ArgF : ThrKind.{u} → Type u
  | .fork => Fml × Fml
  | .stop => PUnit
  | .join => 𝔸
  | .detach => 𝔸
  | .newlock => Fml
  | .acquire => 𝔸
  | .release => 𝔸
  | .destroy => 𝔸

instance ThrKind.instArgF (k : ThrKind.{u}) : Nominal 𝔸 (ThrKind.ArgF 𝔸 Fml k) :=
  match k with
  | .fork => inferInstanceAs (Nominal 𝔸 (Fml × Fml))
  | .stop => Nominal.discrete 𝔸 PUnit
  | .join => inferInstanceAs (Nominal 𝔸 𝔸)
  | .detach => inferInstanceAs (Nominal 𝔸 𝔸)
  | .newlock => inferInstanceAs (Nominal 𝔸 Fml)
  | .acquire => inferInstanceAs (Nominal 𝔸 𝔸)
  | .release => inferInstanceAs (Nominal 𝔸 𝔸)
  | .destroy => inferInstanceAs (Nominal 𝔸 𝔸)

/-- The argument of a thread node, with its formulas forgotten. -/
def ThrKind.forgetArg : (k : ThrKind.{u}) → ThrKind.ArgF 𝔸 Fml k → ThrKind.Arg 𝔸 k
  | .fork, _ => PUnit.unit
  | .stop, _ => PUnit.unit
  | .join, a => a
  | .detach, a => a
  | .newlock, _ => PUnit.unit
  | .acquire, ℓ => ℓ
  | .release, ℓ => ℓ
  | .destroy, ℓ => ℓ

variable (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- The signature of thread trees with formulas: the actions of `S`, and the thread nodes, of which
`fork` and `newlock` carry formulas. -/
def thrSigF : ActSig.{u} where
  Kind := S.Kind ⊕ ThrKind.{u}
  Arg := Sum.elim S.Arg (ThrKind.ArgF 𝔸 Fml)
  Ret := Sum.elim S.Ret (ThrKind.Ret 𝔸)

instance thrSigF.instArg (k : (thrSigF 𝔸 Fml S).Kind) : Nominal 𝔸 ((thrSigF 𝔸 Fml S).Arg k) :=
  match k with
  | .inl k => inferInstanceAs (Nominal 𝔸 (S.Arg k))
  | .inr k => inferInstanceAs (Nominal 𝔸 (ThrKind.ArgF 𝔸 Fml k))

instance thrSigF.instRet (k : (thrSigF 𝔸 Fml S).Kind) : Nominal 𝔸 ((thrSigF 𝔸 Fml S).Ret k) :=
  thrSig.instRet 𝔸 S k

/-- The argument of a node, with its formulas forgotten. -/
def thrSigF.forgetArg : (k : (thrSigF 𝔸 Fml S).Kind) → (thrSigF 𝔸 Fml S).Arg k → (thrSig 𝔸 S).Arg k
  | .inl _, v => v
  | .inr k, v => ThrKind.forgetArg 𝔸 Fml k v

/-- The action of a node, with its formulas forgotten.  The kind is the same. -/
def thrSigF.forgetAct (a : (thrSigF 𝔸 Fml S).Act) : (thrSig 𝔸 S).Act :=
  ⟨a.kind, thrSigF.forgetArg 𝔸 Fml S a.kind a.arg⟩

end Sig

/-- The results of a node are those of the node with its formulas forgotten. -/
def thrSigF.forgetRet (𝔸 Fml : Type u) (S : ActSig.{u}) (a : (thrSigF 𝔸 Fml S).Act) :
    (thrSig 𝔸 S).R (thrSigF.forgetAct 𝔸 Fml S a) ≃ (thrSigF 𝔸 Fml S).R a :=
  Equiv.refl _

/-! ## The tree with its formulas forgotten -/

namespace Tree

section Forget

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X : Type u}

/-- A thread tree with its formulas forgotten: a tree of `Thread/Sig.lean`. -/
noncomputable def forget (c : Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSig 𝔸 S).R X :=
  mapSig (thrSigF.forgetAct 𝔸 Fml S) (thrSigF.forgetRet 𝔸 Fml S) c

theorem forget_ret (x : X) :
    forget (ret x : Tree (thrSigF 𝔸 Fml S).R X) = (ret x : Tree (thrSig 𝔸 S).R X) :=
  mapSig_ret _ _ x

theorem forget_bot : forget (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = (⊥ : Tree (thrSig 𝔸 S).R X) :=
  mapSig_bot _ _

/-- A node is the node of the same kind, with the argument forgotten. -/
theorem forget_node (k : (thrSigF 𝔸 Fml S).Kind) (v : (thrSigF 𝔸 Fml S).Arg k)
    (κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    forget (node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨k, thrSigF.forgetArg 𝔸 Fml S k v⟩ : (thrSig 𝔸 S).Act) fun r => forget (κ r) :=
  mapSig_node (thrSigF.forgetAct 𝔸 Fml S) (thrSigF.forgetRet 𝔸 Fml S)
    (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

theorem forget_eq_ret {c : Tree (thrSigF 𝔸 Fml S).R X} {x : X}
    (h : forget c = (ret x : Tree (thrSig 𝔸 S).R X)) : c = ret x :=
  mapSig_eq_ret_iff.1 h

end Forget

end Tree

/-! ## Precise formulas -/

section Precise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- A formula is precise: no part has two sub-parts in its meaning. -/
def Precise (sem : Fml → Set (Part 𝔸 W Fml)) (P : Fml) : Prop :=
  ∀ z p p', p ∈ sem P → p' ∈ sem P → Sub p z → Sub p' z → p = p'

end Precise

/-- The type of a relation of safety with the split determined. -/
abbrev SafeRelD (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) [DecidableEq 𝔸] : Type u :=
  (Finset 𝔸 → Set (X × Part 𝔸 W Fml)) → (Finset 𝔸 → Set (Part 𝔸 W Fml)) → Finset 𝔸 →
    Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of safety with the split determined: a clause for each kind of node. -/
structure SafeDF (R : SafeRelD 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- at `ret x`, the part is in the postcondition -/
  ret : ∀ x, c = Tree.ret x → (x, p) ∈ Q D
  /-- at `stop`, the part is in the second postcondition -/
  stop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → p ∈ Sp D
  /-- an action of the model: it does not fault from the part and a frame, and each step keeps
  the frame -/
  base : ∀ (k : S.Kind) (v : S.Arg k) κ, c = Tree.node ⟨.inl k, v⟩ κ → ∀ g w, Join p.1 g w →
    M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)
  /-- `fork[P, Q]`: `P` is precise, and the part has a sub-part in its meaning.  The child is safe with
  it, for `Q` at `stop`; the parent with the other side and the handle. -/
  fork : ∀ (P Qf : Fml) κ, c = Tree.node ⟨.inr .fork, (P, Qf)⟩ κ →
    Precise sem P ∧ ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p ∧ ∀ a ∉ D,
      R (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp'
  /-- `join a`: the part has the handle; the rest goes on with any part of the formula -/
  join : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .join, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧
      ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p'
  /-- `detach a`: the part has the handle, and the formula has only the empty part -/
  detach : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .detach, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 W Fml),
    Join p₀ (hdl W a Qf) p ∧ (∀ pq ∈ sem Qf, pq = emp) ∧ R Q Sp D (κ PUnit.unit) p₀
  /-- `newlock[R]`: `R` is precise, and the part has a sub-part in its meaning; the rest goes on
  with the whole cell -/
  newlock : ∀ (Rf : Fml) κ, c = Tree.node ⟨.inr .newlock, Rf⟩ κ →
    Precise sem Rf ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem Rf ∧ Join pR p₀ p ∧
      ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' → R Q Sp (insert ℓ D) (κ ℓ) p'
  /-- `acquire ℓ`: the part has a cell that is not held; it goes on with the cell held and any
  part of the formula -/
  acquire : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        R Q Sp (D ∪ supp pR) (κ PUnit.unit) p'
  /-- `release ℓ`: the part has a held cell, and a part of the formula; the rest goes on with
  the cell not held -/
  release : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧ Join p₀ (cell W ℓ cl) p ∧
      pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧
      ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' → R Q Sp D (κ PUnit.unit) p'
  /-- `destroy ℓ`: the part has the whole cell, not held; the rest goes on with any part of the
  formula -/
  destroy : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
    ∃ (Rf : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false Rf)) p ∧
      ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p'

/-- The greatest relation with the clauses.  The thread tree `c` is safe with the part `p`, with
the split determined, knowing `D`, for `Q` at `ret` and `Sp` at `stop`. -/
def SafeD : SafeRelD 𝔸 S W Fml X := fun Q Sp D c p =>
  ∃ R : SafeRelD 𝔸 S W Fml X, R Q Sp D c p ∧
    ∀ Q Sp D c p, R Q Sp D c p → M.SafeDF sem R Q Sp D c p

end Machine

end SSA
