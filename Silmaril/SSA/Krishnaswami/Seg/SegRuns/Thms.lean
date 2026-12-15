module

public import Silmaril.SSA.Krishnaswami.Seg.SegRuns.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegRuns.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

omit [Infinite 𝔸] in
/-- An environment with names, with the marks, is an environment with names. -/
theorem Named.marks {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.marks.Named G :=
  Named.proof_marks hN

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- The state of an environment with the marks has the names of the state. -/
theorem supports_marks {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {s : Set 𝔸} {q : E.Q}
    (m : Seg.Mark) : Supports s (E.withMarks q m) ↔ Supports s q :=
  proof_supports_marks m

end Env

namespace Machine

variable (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {M}

/-- The names of the first configuration of a run from a position are known. -/
theorem aKnown_marks (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) : AKnown E.marks D c.1 p.1 (E.withMarks p.2.1 1) :=
  proof_aKnown_marks hN c p hD

/-- A run to an exit from a set of names known, taken from another: the same marks and the same
class of the end. -/
theorem segFam_ex_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸} (D' : Finset 𝔸)
    (hD : segKnown G c p ⊆ D) {B N : Finset 𝔸} {x : X} {h' : W} {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q' m)) :
    ∃ (B' N' : Finset 𝔸) (x' : X) (h'' : W) (q'' q₀ : E.FsQ), q₀.1 = q' ∧
      M.AExits E.marks D' c.1 p.1 (E.withMarks p.2.1 1) B' N' x' h'' (E.withMarks q''.1 m) ∧
      Res.mk (B' ∪ N') (x', (h'', q'')) = Res.mk (B ∪ N) (x, (h', q₀)) :=
  proof_segFam_ex_change hE hI hW hN c p D' hD e

/-- The ends that the runs show do not depend on the names known from which the runs are
taken, if they have the names of `E`, of the tree, of the part and of the state. -/
theorem segFam_ex_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) (m : Seg.Mark) (o : Res 𝔸 (X × (W × E.FsQ))) :
    (m, o) ∈ (M.segFam E G c p).ex ↔ ∃ (B N : Finset 𝔸) (x : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q'.1 m) ∧
      o = Res.mk (B ∪ N) (x, (h', q')) :=
  proof_segFam_ex_iff hE hI hW hN c p hD m o

end Machine

end SSA
