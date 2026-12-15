module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesWait.Part3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

variable (E)

variable {E}

variable (E)

/-- What the unit of the segments shows from a position: the result `x` at each position that the
moves reach, under the names made, at a representative whose names are apart from `x`; it covers
the states passed, diverges nowhere, and is infinite if the moves are. -/
theorem segN_ret_run (E : NEnv 𝔸 P L) {X : Type u} [Nominal 𝔸 X] (x : X) (p : P) :
    ((segN.{a, u} 𝔸 E).ret x).1.1 p =
      { ex := {e | ∃ N p', NMoves E e.1 p N p' ∧
          e.2 = kmap (supp x) (fun _ : Pt.{u} => x) (Res.mk N (Pt.pt, p'))}
        dead := {d | ∃ m N p', NMoves E m p N p' ∧ d = Res.mk N (E.cov p')}
        inf := NMInf E p } :=
  proof_segN_ret_run E x p

/-- An end of the unit: the result at a position that the moves reach, under the names made, if
these are apart from the result. -/
theorem segN_ret_end (E : NEnv 𝔸 P L) {X : Type u} [Nominal 𝔸 X] (x : X) {p p' : P} {m : Mark}
    {N : Finset 𝔸} (h : NMoves E m p N p') (hN : Disjoint N (supp x)) :
    (m, Res.mk N (x, p')) ∈ (((segN.{a, u} 𝔸 E).ret x).1.1 p).ex := by
  rw [segN_ret_run]
  exact ⟨N, p', h, (kmap_mk (t := fun _ : Pt.{u} => x)
    (fun π hπ _ => smul_eq_of_fixes_supp hπ) hN Pt.pt p').symm⟩

end SSA.Seg
