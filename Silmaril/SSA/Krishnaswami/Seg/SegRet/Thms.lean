module

public import Silmaril.SSA.Krishnaswami.Seg.SegIn.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegRet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegRet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the runs of `ret x` show is the unit of the segments (model 5.8; (G3), the unit)

The runs of `ret x` beside `E` are the moves of `E` while its frames fit the part.  The unit of
the segments beside `E.nenv hN` is "wait, then `x`": the moves of `E.nenv hN` between positions.
The two differ in the names: a move of a run makes names apart from all the names known, which
include those of `x` and those made before; a move between positions makes names apart from the
names of `E` and of the position.  They show the same classes.

* `AExits.ret_moves`: a run of `ret x` is moves between positions.
* `moves_run`: moves between positions, from the image of a position under a permutation, are a
  run of `ret x` from any set of names known; the names made are taken anew, and the class of the
  end is the same.
* `NMoves.exists_marked`: among moves whose mark is marked, one is marked.
* `segFam_ret`: what the runs of `ret x` show is what the unit of the segments shows.
* `segEl_ret`: so `segEl` takes `ret x` to "wait, then `x`".
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Seg

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L] {E : NEnv 𝔸 P L}

/-- Among moves whose mark is marked, one is marked. -/
theorem NMoves.exists_marked {m : Mark} {p p' : P} {N : Finset 𝔸} (h : NMoves E m p N p')
    (hm : m.marked = true) :
    ∃ m₁ N₁ p₁ N₀ p₂ m₂ N₂, NMoves E m₁ p N₁ p₁ ∧ E.move p₁ N₀ true p₂ ∧
      NMoves E m₂ p₂ N₂ p' :=
  NMoves.proof_exists_marked h hm

end Seg

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- A run of `ret x` beside `E` with the marks is moves between positions. -/
theorem AExits.ret_moves (hN : E.Named G) {D : Finset 𝔸} {t : Tree S.R X} {h h' : W}
    {s s' : E.marks.Q} {B N : Finset 𝔸} {x' : X} (e : M.AExits E.marks D t h s B N x' h' s') :
    ∀ {x : X}, t = Tree.ret x → G ∪ supp h ⊆ D →
      ∀ hs : Supports (↑D : Set 𝔸) (s : E.Q × Seg.Mark).1,
      B = ∅ ∧ x' = x ∧ h' = h ∧ ∃ (q' : E.FsQ) (m : Seg.Mark),
        q'.1 = (s' : E.Q × Seg.Mark).1 ∧
        (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
        Seg.NMoves (E.nenv hN) m (h, Env.FsQ.of (s : E.Q × Seg.Mark).1 hs) N (h, q') :=
  @AExits.proof_ret_moves 𝔸 _ _ S W _ _ _ M X _ E _ G hN D t h h' s s' B N x' e

/-- A run of `ret x` to a configuration makes no step. -/
theorem ARuns.of_ret_eq {E : Env 𝔸 W} {D : Finset 𝔸} {t c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D t h q B N c' h' q') :
    ∀ {x : X}, t = Tree.ret x → B = ∅ ∧ c' = Tree.ret x ∧ h' = h :=
  @ARuns.proof_of_ret_eq 𝔸 _ _ S W _ _ _ M X _ E D t c' h h' q q' B N r

/-- Moves between positions, from the image of a position under a permutation that fixes the
names of `E`, are a run of `ret x` from any set of names known.  The names are taken anew: the
end is the image of the position reached under another such permutation, and its class is the
image of the class. -/
theorem moves_run (hN : E.Named G) (x : X) {m : Seg.Mark} {p p' : W × E.FsQ} {N : Finset 𝔸}
    (nm : Seg.NMoves (E.nenv hN) m p N p') :
    ∀ (π : FinPerm 𝔸), (∀ a ∈ G, π a = a) → ∀ D : Finset 𝔸, G ∪ supp (π • p) ⊆ D →
      ∀ m₁ : Seg.Mark, ∃ (N' : Finset 𝔸) (ρ : FinPerm 𝔸), (∀ a ∈ G, ρ a = a) ∧
        (ρ • p').1 = (π • p).1 ∧
        M.AExits E.marks D (Tree.ret x) (π • p).1 (E.withMarks (π • p).2.1 m₁) ∅ N' x (π • p).1
          (E.withMarks (ρ • p').2.1 (m₁ * m)) ∧
        Res.mk N' (Seg.Pt.pt.{u}, ρ • p') = π • Res.mk N (Seg.Pt.pt.{u}, p') :=
  proof_moves_run hN x nm

/-- What the runs of `ret x` beside `E` show from a position is what the unit of the segments
beside `E.nenv hN` shows. -/
theorem segFam_ret (hN : E.Named G) (x : X) (p : W × E.FsQ) :
    M.segFam E G (FsTree.ret x : FsTree 𝔸 S X) p =
      ((Seg.segN.{_, u} 𝔸 (E.nenv hN)).ret x).1.1 p :=
  proof_segFam_ret hN x p

/-- `segEl` takes the unit of the trees to "wait, then `x`": the unit of the segments. -/
theorem segEl_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (x : X) :
    segEl hE hI hW hN (FsTree.ret x : FsTree 𝔸 S X) =
      (Seg.nseg 𝔸 (E.nenv hN).div).waitRet (Seg.waitS (E.nenv hN)) x :=
  Subtype.ext (funext fun p => segFam_ret hN x p)

end Machine

end SSA
