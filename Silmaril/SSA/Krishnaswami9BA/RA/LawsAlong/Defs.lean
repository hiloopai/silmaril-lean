module

public import Silmaril.SSA.Krishnaswami9BA.RA.Along.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsAlong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The heap rules along a changing frame, in the RA machine (notes/concurrent/ra/proofs.md (RA-Q))

The SC development has the heap rules along frames: `Std.agreeNom_read`, `agreeNom_write_same`,
`agreeNom_write_write`, `agreeNom_write_free`, `agreeNom_alloc_write`, `agreeNom_alloc_free` and
`agreeNom_commute` (`Std/HeapAlong.lean`), each `Machine.AgreeNom n c c' h`: beside every environment
with names the two trees show the same from the part `h`.  With (RA-G) (`RA/Along.lean`) the same
holds of the runs at a current view in an RA machine, erased.

* `Over.AgreeAt R n V c c' p`: at the view `V` from the part `p`, beside every environment of RA
  frames with names, the trees `c` and `c'` show the same, erased: the erased ends
  (`Over.AExitsTo`), the states of the environment covered, the divergences, the infinite runs.
* `Over.agreeAt_of_agreeNom`: **(RA-Q) along frames, from the SC rule.**  If `c ≈_∥ c'` on the
  erasure of the part in the SC machine, the view is current for the part, and neither tree faults
  from the erasure of the part, then `AgreeAt`.
* `Machine.not_faults_op`, `Machine.not_faults_bind_op`, `Machine.not_faults_two`: a tree of one
  action, of an action and a tree, and of two local actions from two separate parts, does not
  fault.
* At the RA machine of the standard model with the ghost step, `overT 𝔸`:
  `along_read`, `along_write_same`, `along_write_write`, `along_write_free`, `along_alloc_write`,
  `along_alloc_free`, `along_commute`.  The hypotheses are those of the SC rule at the erased part,
  the currency of the view, and that both sides do not fault from the erased part: for
  `write-free` this is that the part has the cell, which the SC rule does not ask.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-! ## Trees that do not fault -/

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem not_faults_op {a : S.Act} {w : W} (h : M.step a w ≠ none) :
    ¬ M.Faults (Tree.op a) w :=
  fun hf => h (faults_op_iff.1 hf)

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

/-- At the view `V` from the part `p`, beside every environment of RA frames with names, from
every state whose frame fits `p`, when the names `s` are known, the trees `c` and `c'` show the same,
erased: the erased ends, the states that a run comes to, the states at which a run diverges, and
the infinite runs. -/
structure AgreeAt (s : Finset 𝔸) (V : RA.View 𝔸) (c c' : Tree S.R X) (p : Mem) : Prop where
  /-- the erased ends -/
  exits : ∀ (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits p q →
    ∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (X × W)),
      R.AExitsTo E D V c p q N q'' o ↔ R.AExitsTo E D V c' p q N q'' o
  /-- the states covered -/
  covers : ∀ (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits p q → ∀ q' : E.Q,
      (R.ACovers E D V c p q q' ↔ R.ACovers E D V c' p q q')
  /-- the divergences -/
  divAt : ∀ (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits p q → ∀ q' : E.Q,
      (R.ADivAt E D V c p q q' ↔ R.ADivAt E D V c' p q q')
  /-- the infinite runs -/
  infs : ∀ (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits p q →
    (R.AInfs E D V c p q ↔ R.AInfs E D V c' p q)

end Over

end RAV

end SSA
