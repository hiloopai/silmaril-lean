module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqRefl

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefl.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-! ## Cells -/

section Cells

variable {ℓ : 𝔸} {c cz : LCell Fml} {e z z' : Part 𝔸 W Fml}

/-- A share of a lock is made held, or not held.  The cell of the whole part changes with it.  The
other shares are not held: this share is, or none is. -/
theorem cell_set (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some cz)
    (hs : c.held = true ∨ cz.held = false) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld b), z.2.2.2) :=
  proof_cell_set hj hz hs b

/-- If a share that is not held can be made held, the cell of the whole part is not held. -/
theorem cell_unheld (hj : Join e (cell W ℓ c) z) (hc : c.held = false)
    (hj' : Join e (cell W ℓ (c.setHeld true)) z') (hz : z.2.2.1.val ℓ = some cz) :
    cz.held = false :=
  proof_cell_unheld hj hc hj' hz

end Cells

namespace LocksPrecise

variable {sem : Fml → Set (Part 𝔸 W Fml)} {p q z : Part 𝔸 W Fml}

theorem sub (hs : Sub p z) (hz : LocksPrecise sem z) : LocksPrecise sem p :=
  proof_sub hs hz

theorem join (hp : LocksPrecise sem p) (hj : Join p q z) (hq : LocksPrecise sem q) :
    LocksPrecise sem z :=
  proof_join hp hj hq

theorem cell {ℓ : 𝔸} {c : LCell Fml} (h : Precise sem c.fml) : LocksPrecise sem (cell W ℓ c) :=
  proof_cell h

theorem hdl {a : 𝔸} {Q : Fml} : LocksPrecise sem (hdl W a Q) :=
  proof_hdl

end LocksPrecise

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## The clause gives one thing -/

/-- The clause of a thread node in safety, which is for one split of the part, holds of every part
that the clause gives: the split is determined.  At a `release` this uses that the formula of the
lock is precise.  The names of the parts are known, and their locks have precise formulas. -/
theorem SafeDF.gives {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hW1 : NomSepAlg.W1 𝔸 W) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hF₀ : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ G) (hL : LocksPrecise sem p) {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}
    {G' : Finset 𝔸} {p' : Part 𝔸 W Fml} (hg : Gives sem G p k v r m G' p') :
    R (m.post Q) (m.stop sem Sp) G' (κ r) p' ∧ supp p' ⊆ G' ∧ LocksPrecise sem p' :=
  SafeDF.proof_gives hW1 hsemL hF₀ hp hL hg

/-! ## The bisimulation of the first segment, and reflexivity -/

/-- `~` is included in `≈_T` on the safe trees: two trees related by the bisimulation of the first
segment (`Thread/Bisim.lean`), both safe at a part whose names are known and whose locks have
precise formulas, are equal at the type there.  The postconditions are monotone in the names
known.

`~` relates the continuations of a thread node at every result, and `≈_T` asks them at the results
that the clause of the node gives, with the part it gives.  Safety is carried to the ends of the
first segments by `SafeD.aexits`, and through a thread node by `SafeDF.gives`. -/
theorem Bisim.tEq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (hb : M.Bisim c c') (hs : M.SafeD sem Q Sp D c p) (hs' : M.SafeD sem Q Sp D c' p) :
    M.TEq sem Q Sp D c c' p :=
  Bisim.proof_tEq hI hW hsemL hQ hSp hp hL hb hs hs'

/-- (G5) (a), reflexivity: a safe tree is equal to itself at the type, at a part whose names are
known and whose locks have precise formulas.  The postconditions are monotone in the names
known.  It is `Bisim.tEq` at the reflexivity of `~`. -/
theorem TEq.refl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hL : LocksPrecise sem p) (hs : M.SafeD sem Q Sp D c p) :
    M.TEq sem Q Sp D c c p :=
  Bisim.tEq hI hW hsemL hQ hSp hp hL (Bisim.refl ⟨D, hs.supports⟩) hs hs

end Machine

end SSA
