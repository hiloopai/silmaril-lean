module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Parts.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (sem : Fml → Set (Part 𝔸 W Fml))
  {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of safety with the split determined: a clause for each kind of node. -/
structure SafeDFRev (R : SafeRelD 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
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
  /-- `release ℓ`: the part has a held cell, whose formula is precise, and a part of the formula;
  the rest goes on with the cell not held -/
  release : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ →
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧ Precise sem cl.fml ∧
      Join p₀ (cell W ℓ cl) p ∧
      pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧
      ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' → R Q Sp D (κ PUnit.unit) p'
  /-- `destroy ℓ`: the part has the whole cell, not held; the rest goes on with any part of the
  formula -/
  destroy : ∀ (ℓ : 𝔸) κ, c = Tree.node ⟨.inr .destroy, ℓ⟩ κ →
    ∃ (Rf : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false Rf)) p ∧
      ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p'

/-- The greatest relation with the clauses.  The thread tree `c` is safe with the part `p`, with
the split determined, knowing `D`, for `Q` at `ret` and `Sp` at `stop`. -/
def SafeDRev : SafeRelD 𝔸 S W Fml X := fun Q Sp D c p =>
  ∃ R : SafeRelD 𝔸 S W Fml X, R Q Sp D c p ∧
    ∀ Q Sp D c p, R Q Sp D c p → M.SafeDFRev sem R Q Sp D c p

end Machine

end SSA
