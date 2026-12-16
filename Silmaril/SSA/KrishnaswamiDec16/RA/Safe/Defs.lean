module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Act.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Safe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# RA-safety, at a view (notes/concurrent/ra/model.md R6)

Safety of a thread tree in the RA model.  The trees are those of the SC model, over
`thrSigF 𝔸 Fml S`; a thread has a view beside its part; an action is run at the view by a machine
over `S.withView 𝔸` and returns the new view; `fork`, `join` and the locks carry views.

The meaning of a formula at a view is a parameter: `RSem 𝔸 Mem Fml`, a family of sets of RA parts
indexed by formulas and views.  The reading of step 1, through `erase` and `Cur`, is one instance
(`Over.semUp`, `RA/Cons.lean`).  Nothing here uses an erasure.

* `RSem 𝔸 Mem Fml`: the meaning of a formula at a view.  `RSem.Mono`: it is monotone in the view.
* `RPrecise semR P`: at each view, no part has two sub-parts in the meaning of `P`.
* `RPostQ`, `RPostS`: a postcondition at `ret`, of a result, a view and a part; at `stop`, of a view
  and a part.  Both depend on the names known, as in `Thread/Parts.lean`.
* `stopPost semR Q`: the postcondition at `stop` of a child with the handle formula `Q`:
  `{ (V', q) | q ∈ ⟦Q⟧_RA(V') }`.
* `RSafeDF MR semR R`: one unfolding, a clause for each kind of node: the clauses of `Machine.SafeDF`
  with a view.  The names known have the names of the view.
* `RSafeD MR semR Q Sp D V c p`: the greatest relation with the clauses.  The thread tree `c` is
  RA-safe at the view `V` with the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop`.
  `RSafeD.unfold`, `RSafeD.fold`, `RSafeD.coind`.
* `rSafeD_ret_iff`, `rSafeD_bot`, `rSafeD_stop_iff`: it holds of something.
* `RSafeD.rel`: more names known and weaker postconditions, for a relation between the sets of
  names known.  `RSafeD.conseq`: the rule of consequence, for any postconditions.
  `RSafeD.weaken`: more names known.

The partial mode only: no level and no lockset.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The meaning of a formula at a view: a set of RA parts. -/
abbrev RSem (𝔸 : Type) (Mem Fml : Type) : Type := Fml → RA.View 𝔸 → Set (Part 𝔸 Mem Fml)

/-- The meaning of each formula is monotone in the view. -/
def RSem.Mono {Mem Fml : Type} (semR : RSem 𝔸 Mem Fml) : Prop :=
  ∀ (Q : Fml) (V V' : RA.View 𝔸), V ≤ V' → semR Q V ⊆ semR Q V'

/-- A formula is precise at each view: no part has two sub-parts in its meaning at a view. -/
def RPrecise {Mem Fml : Type} [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] (semR : RSem 𝔸 Mem Fml)
    (P : Fml) : Prop :=
  ∀ (V : RA.View 𝔸) (z p p' : Part 𝔸 Mem Fml), p ∈ semR P V → p' ∈ semR P V → Sub p z →
    Sub p' z → p = p'

/-- A postcondition at `ret`: of a result, a view and a part, with the names known. -/
abbrev RPostQ (𝔸 : Type) (Mem Fml X : Type) : Type :=
  Finset 𝔸 → Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)

/-- A postcondition at `stop`: of a view and a part, with the names known. -/
abbrev RPostS (𝔸 : Type) (Mem Fml : Type) : Type :=
  Finset 𝔸 → Set (RA.View 𝔸 × Part 𝔸 Mem Fml)

/-- The postcondition at `stop` of a child with the handle formula `Q`: the part is in the meaning
of `Q` at the view at which the child stops. -/
def stopPost {Mem Fml : Type} (semR : RSem 𝔸 Mem Fml) (Q : Fml) : RPostS 𝔸 Mem Fml :=
  fun _ => {y | y.2 ∈ semR Q y.1}

/-- The type of a relation of RA-safety. -/
abbrev RSafeRel (𝔸 : Type) (S : ActSig.{0}) (Mem Fml X : Type) [DecidableEq 𝔸] : Type :=
  RPostQ 𝔸 Mem Fml X → RPostS 𝔸 Mem Fml → Finset 𝔸 → RA.View 𝔸 →
    Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 Mem Fml → Prop

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) {X : Type} [Nominal 𝔸 X]

/-- One unfolding of RA-safety: a clause for each kind of node.  They are the clauses of
`Machine.SafeDF` with a view.  An action is run at the view and returns the new view.  The child
of a `fork` starts at the view of its parent.  `join`, `acquire` and `destroy` take a part of the
formula at any view, and go on at the join of the two views.  `newlock` and `release` give up a part
of the formula at the view of the thread. -/
structure RSafeDF (R : RSafeRel 𝔸 S Mem Fml X) (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml)
    (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 Mem Fml) :
    Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the names known have the names of the view -/
  view : supp (𝔸 := 𝔸) V ⊆ D
  /-- at `ret x`, the result, the view and the part are in the postcondition -/
  ret : ∀ x, c = Tree.ret x → (x, V, p) ∈ Q D
  /-- at `stop`, the view and the part are in the second postcondition -/
  stop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → (V, p) ∈ Sp D
  /-- an action of the model, at the view: it does not fault from the part and a frame, and each
  step keeps the frame and gives the new view -/
  base : ∀ (k : S.Kind) (v : S.Arg k) κ, c = Tree.node ⟨.inl k, v⟩ κ → ∀ g m, Join p.1 g m →
    MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none ∧
      ∀ B b V' m', MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' → Disjoint B D →
        ∃ p', Join p' g m' ∧
          R Q Sp (D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) V' (κ b)
            (p', p.2)
  /-- `fork[P, Q]`: `P` is precise, and the part has a sub-part in its meaning at the view.  The child
  is safe at the view with it, for `Q` at `stop`, at the view at which it stops; the parent with the
  other side and the handle. -/
  fork : ∀ (P Qf : Fml) κ, c = Tree.node ⟨.inr .fork, (P, Qf)⟩ κ →
    RPrecise semR P ∧ ∃ pc pp : Part 𝔸 Mem Fml, pc ∈ semR P V ∧ Join pc pp p ∧ ∀ a ∉ D,
      R (fun _ => ∅) (stopPost semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' → R Q Sp (insert a D) V (κ (Sum.inl a)) pp'
  /-- `join a`: the part has the handle; the rest goes on with any part of the formula at any view,
  at the join of the views -/
  join : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .join, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 Mem Fml),
    Join p₀ (hdl Mem a Qf) p ∧
      ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
        R Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p'
  /-- `detach a`: the part has the handle, and the formula has only the empty part, at each view -/
  detach : ∀ (a : 𝔸) κ, c = Tree.node ⟨.inr .detach, a⟩ κ → ∃ (Qf : Fml) (p₀ : Part 𝔸 Mem Fml),
    Join p₀ (hdl Mem a Qf) p ∧ (∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp) ∧
      R Q Sp D V (κ PUnit.unit) p₀
  /-- `newlock[R]`: `R` is precise, and the part has a sub-part in its meaning at the view; the rest
  goes on with the whole cell, at the view -/
  newlock : ∀ (Rf : Fml) κ, c = Tree.node ⟨.inr .newlock, Rf⟩ κ →
    RPrecise semR Rf ∧ ∃ pR p₀ : Part 𝔸 Mem Fml, pR ∈ semR Rf V ∧ Join pR p₀ p ∧
      ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
        R Q Sp (insert ℓ D) V (κ ℓ) p'
  /-- `acquire ℓ`: the part has a cell that is not held; it goes on with the cell held and any
  part of the formula at any view, at the join of the views -/
  acquire : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 Mem Fml), cl.held = false ∧ Join p₀ (cell Mem ℓ cl) p ∧
      ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
        Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
          R Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p'
  /-- `release ℓ`: the part has a held cell, whose formula is precise, and a part of the formula at
  the view; the rest goes on with the cell not held, at the view -/
  release : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 Mem Fml), cl.held = true ∧ RPrecise semR cl.fml ∧
      Join p₀ (cell Mem ℓ cl) p ∧
      pR ∈ semR cl.fml V ∧ Join pR p₁ p₀ ∧
      ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' → R Q Sp D V (κ PUnit.unit) p'
  /-- `destroy ℓ`: the part has the whole cell, not held; the rest goes on with any part of the
  formula at any view, at the join of the views -/
  destroy : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
    ∃ (Rf : Fml) (p₀ : Part 𝔸 Mem Fml), Join p₀ (cell Mem ℓ (LCell.full false Rf)) p ∧
      ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
        R Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p'

/-- **RA-safety.**  The greatest relation with the clauses.  The thread tree `c` is RA-safe at the
view `V` with the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop`. -/
def RSafeD : RSafeRel 𝔸 S Mem Fml X := fun Q Sp D V c p =>
  ∃ R : RSafeRel 𝔸 S Mem Fml X, R Q Sp D V c p ∧
    ∀ Q Sp D V c p, R Q Sp D V c p → RSafeDF MR semR R Q Sp D V c p

end RAV

end SSA
