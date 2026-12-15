module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesWait.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

theorem NMoves.trans {m m' : Mark} {p p₁ p₂ : P} {N N' : Finset 𝔸} (h : NMoves E m p N p₁)
    (h' : NMoves E m' p₁ N' p₂) : NMoves E (m * m') p (N ∪ N') p₂ :=
  NMoves.proof_trans h h'

/-- A run with no move stays where it is and makes no name. -/
theorem NMoves.eq_of_not_moved {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p')
    (hm : m.moved = false) : N = ∅ ∧ p' = p := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | head _ _ => simp at hm

theorem NMoves.smul {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p')
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ E.G, π a = a) :
    NMoves E m (π • p) (N.map π.toEmbedding) (π • p') :=
  NMoves.proof_smul h hπ

/-- The names made are apart from the names of the environment. -/
theorem NMoves.fresh {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p') :
    Disjoint N E.G :=
  NMoves.proof_fresh h

theorem NMoves.made {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p') :
    supp p' ⊆ E.G ∪ (supp p ∪ N) :=
  NMoves.proof_made h

theorem NMInf.unfold {p : P} (h : NMInf E p) :
    ∃ m N p', NMoves E m p N p' ∧ m.marked = true ∧ NMInf E p' :=
  NMInf.proof_unfold h

theorem NMInf.of_moves {m : Mark} {p p₁ : P} {N : Finset 𝔸} (hr : NMoves E m p N p₁)
    (h : NMInf E p₁) : NMInf E p :=
  NMInf.proof_of_moves hr h

theorem NMInf.smul {p : P} (h : NMInf E p) {π : FinPerm 𝔸} (hπ : ∀ a ∈ E.G, π a = a) :
    NMInf E (π • p) :=
  NMInf.proof_smul h hπ

variable (E)

theorem nsupp_waitN : NSupp E.G fun (_ : Pt.{0}) p => (waitN E p : NObs 𝔸 P L Pt.{u}) :=
  proof_nsupp_waitN E

/-- The waiting element.  Its ends are the classes of the positions that the moves reach, under
the names made; it covers the states that it passes, diverges nowhere, and is infinite if the
moves are. -/
def waitS : NSeg E.div Pt.{u} :=
  ⟨waitN E, ⟨E.G, nsupp_waitN E⟩, fun p m o h hm => by
    obtain ⟨N, p', h, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h.eq_of_not_moved hm
    rfl⟩

variable {E}

/-- After moves, waiting from the class of the position reached is waiting from the position,
under the names made. -/
theorem ext_waitN {m : Mark} {p p₁ : P} {N : Finset 𝔸} (h : NMoves E m p N p₁) :
    ext (fun (_ : Pt.{u}) p => (waitN E p : NObs 𝔸 P L Pt.{u})) (Res.mk N (Pt.pt, p₁)) =
      nuO N (waitN E p₁) :=
  ext_mk (nsupp_waitN E).const h.fresh Pt.pt p₁

end SSA.Seg
