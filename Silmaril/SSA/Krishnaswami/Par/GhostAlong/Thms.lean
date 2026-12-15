module

public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations along frames (notes/concurrent/theorems.md (A5))

Each law of notes/concurrent/equations.md 4.8 is stated between two small trees, without the
continuation, as agreement beside every environment with names (`Machine.AgreeNom`), in the
machine `M₀.withGhostT El`.  The continuation is added by `AgreeNom.bind`
(`agreeNom_new_discard_bind` is an instance).

They are proved on what the trees show beside an environment (`AShow`, `Par/GhostMoves.lean`):
a run that exits, a state that is covered, a divergence at a state, infinitely many marked
moves.

Each law is first proved of any machine, from what the steps of its actions are in the frames
of the part:

* `agreeNom_op_discard`: an action that has an outcome and leaves the state, in every frame, can
  be dropped when its result is not used.
* `agreeNom_op_congr`: two actions of one kind with the same step in every frame.

and then read at the ghost steps:

* `agreeNom_observe`: `observe`.
* `agreeNom_exhale_weaken`: `exhale-weaken`.
* `agreeNom_new_discard`: `new-discard`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-- Private names that do not occur can be dropped. -/
theorem Nom.Res.mk_eq_empty {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α]
    {B : Finset 𝔸} {x : α} (h : Disjoint B (supp x)) : Res.mk B x = Res.mk ∅ x :=
  Nom.Res.proof_mk_eq_empty h

/-- A part that has a member of `P`, in a frame: the rest of the part and the frame. -/
theorem join_star {W : Type*} [SepAlg W] {P : Set W} {h g w : W} (hh : h ∈ star P Set.univ)
    (hj : Join h g w) : ∃ p w₀, p ∈ P ∧ Join w₀ p w :=
  proof_join_star hh hj

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- An action that has an outcome and leaves the state, in every frame of the part, can be
dropped when its result is not used: the run with it has one step more, at the same part.  The
names that the step makes are not names of the state, hence not of the part. -/
theorem agreeNom_op_discard (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} {s : Finset 𝔸} {h : W} {u : X}
    (hu : supp u ⊆ s)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O.Nonempty ∧
      ∀ B b w', Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → Disjoint B (supp w) → w' = w) :
    M.AgreeNom s (Tree.bind (Tree.op a) fun _ => (Tree.ret u : Tree S.R X)) (Tree.ret u) h :=
  proof_agreeNom_op_discard hW hu H

/-- One half of `agreeNom_op_congr`. -/
theorem refNom_op_congr {k : S.Kind} {v v' : S.Arg k} {s : Finset 𝔸} {h : W}
    (hv' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v') ⊆ s)
    (H : ∀ g w, Join h g w → M.step ⟨k, v⟩ w = M.step ⟨k, v'⟩ w) :
    M.RefNom s (Tree.op (R := S.R) ⟨k, v⟩) (Tree.op (R := S.R) ⟨k, v'⟩) h :=
  proof_refNom_op_congr hv' H

/-- Two actions of one kind whose steps are the same in every frame of the part agree: one
step on each side. -/
theorem agreeNom_op_congr {k : S.Kind} {v v' : S.Arg k} {s : Finset 𝔸} {h : W}
    (hv : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v) ⊆ s)
    (hv' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v') ⊆ s)
    (H : ∀ g w, Join h g w → M.step ⟨k, v⟩ w = M.step ⟨k, v'⟩ w) :
    M.AgreeNom s (Tree.op (R := S.R) ⟨k, v⟩) (Tree.op (R := S.R) ⟨k, v'⟩) h :=
  proof_agreeNom_op_congr hv hv' H

end General

/-! ## The ghost steps -/

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_step_new (w : W) :
    (M₀.withGhostT El).step (newA 𝔸 S₀ El W) w = some (newSet w) :=
  proof_withGhostT_step_new w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_step_inhale {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (w : W) :
    (M₀.withGhostT El).step (inhA S₀ s 𝓟) w = some (inhaleSet 𝓟 w) :=
  only_step_of (M := M₀.withGhost El) (a := inhA S₀ s 𝓟) trivial w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_step_exhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hd : 𝓟.Determinate) (w : W) :
    (M₀.withGhostT El).step (exhA S₀ s 𝓟) w = orFault (exhaleSet 𝓟 w) :=
  proof_withGhostT_step_exhale hd w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_step_observe {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hf : 𝓟.Functional) (w : W) :
    (M₀.withGhostT El).step (obsA S₀ s 𝓟) w = orFault (observeSet 𝓟 w) :=
  only_step_of (M := M₀.withGhost El) (a := obsA S₀ s 𝓟) hf w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- `exhale` of a determinate family, in a frame of a part that has a member of the family. -/
theorem withGhostT_step_exhale_of (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {e : El s} {w w₀ p : W} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostT El).step (exhA S₀ s 𝓟) w = some {Res.mk ∅ (e, w₀)} :=
  proof_withGhostT_step_exhale_of hW1 hd hj hp

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- `observe` of a functional family, in a frame of a part that has a member of the family. -/
theorem withGhostT_step_observe_of (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {w w₀ p : W} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostT El).step (obsA S₀ s 𝓟) w = some {Res.mk ∅ (e, w)} := by
  rw [withGhostT_step_observe hf, observeSet_eq hf hj hp hW1, orFault_singleton]
  rfl

/-- `observe`: from a part that has `𝓟(e)`, for a functional `𝓟`, the witness is `e`. -/
theorem agreeNom_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {h : W} (hh : h ∈ star (𝓟.sat e) Set.univ) (n : Finset 𝔸) :
    (M₀.withGhostT El).AgreeNom n (observeT S₀ s 𝓟) (Tree.ret e) h :=
  (agreeAlong_op_ret (a := obsA S₀ s 𝓟) (b := e) fun g w hj => by
    obtain ⟨p, w₀, hp, hj'⟩ := join_star hh hj
    exact withGhostT_step_observe_of hW1 hf hj' hp).agreeNom n

/-- `exhale-weaken`: from a part that has `𝓟(e)`, the `exhale` of a precise `𝓟'` that `𝓟` entails
is the `exhale` of `𝓟`. -/
theorem agreeNom_exhale_weaken (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 𝓟' : Fam 𝔸 (El s) W}
    (hPP' : ∀ a, 𝓟.sat a ⊆ 𝓟'.sat a) (hd' : 𝓟'.Determinate) {e : El s} {h : W}
    (hh : h ∈ star (𝓟.sat e) Set.univ) {n : Finset 𝔸} (hn : supp 𝓟 ⊆ n) (hn' : supp 𝓟' ⊆ n) :
    (M₀.withGhostT El).AgreeNom n (exhaleT S₀ s 𝓟') (exhaleT S₀ s 𝓟) h :=
  proof_agreeNom_exhale_weaken hW1 hPP' hd' hh hn hn'

/-- `new-discard`: a name that is not used need not be made. -/
theorem agreeNom_new_discard (hW1 : NomSepAlg.W1 𝔸 W) (n : Finset 𝔸) (h : W) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun _ =>
        (Tree.ret PUnit.unit : Tree (ghostSig 𝔸 S₀ El W).R PUnit))
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_new_discard hW1 n h

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- `new-discard` before a continuation.  The law between the small trees gives the law with a
continuation, by `AgreeNom.bind`. -/
theorem agreeNom_new_discard_bind {Y : Type u} [Nominal 𝔸 Y] {n : Finset 𝔸} {h : W}
    (hh : supp h ⊆ n) {d : Tree (ghostSig 𝔸 S₀ El W).R Y} (hd : Supports (↑n : Set 𝔸) d) :
    (M₀.withGhostT El).AgreeNom n (Tree.bind (newT 𝔸 S₀ El W) fun _ => d) d h :=
  proof_agreeNom_new_discard_bind hE hI hW1 hh hd

end Ghost

end Machine

end SSA
