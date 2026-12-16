module

public import Silmaril.SSA.SpawnLaws.Loops.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Finite
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Map
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Divergence
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Child
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Turn
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Typed
import Silmaril.Proofs.SSA.SpawnLaws.Loops.Example

/-! # Sequential image of spawning loops in Neel Krishnaswami’s SSA calculus -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {c : X → Tree S.R (Z ⊕ X)} {d : Y → Tree S.R (Z ⊕ Y)} {f : X → Tree S.R Y}
  {I : Set (X × W)} {J : Set (Y × W)} {Q : Set (Z × W)} {D : Finset 𝔸}
  (E : M.Equivariant) (N : M.NoInvent)

include E N in
/-- A nominal loop exit always has a finite witness. -/
theorem exits_unroll (sc : FunSupports (↑D : Set 𝔸) c) (x : X) (w : W) (o : Res 𝔸 (Z × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ ∃ n, M.ExitsTo (unroll c n x) w o :=
  Proofs.exits_unroll E N sc x w o

include E in
/-- Coinduction up to fresh representatives of the back-edge outcome. -/
theorem nominal_coind (sc : FunSupports (↑D : Set 𝔸) c) (R : X → W → Prop)
    (next : ∀ x w, R x w → M.Diverges (c x) w ∨ ∃ B y v,
      M.ExitsTo (c x) w (Res.mk B (Sum.inr y, v)) ∧ Disjoint B D ∧ R y v)
    {x : X} {w : W} (h : R x w) : M.Diverges (Tree.dagger c x) w :=
  Proofs.nominal_coind E sc R next h

variable (m : LoopMap M D c d f I J Q)

include E N m

/-- Effectful change of state commutes with finite unrolling. -/
theorem map_unroll (n : ℕ) (x : X) :
    M.Agree (unroll c n x) ((f x).bind (unroll d n)) {h | (x, h) ∈ I} :=
  Proofs.map_unroll E N m n x

/-- All nominal exits agree, including the final memory. -/
theorem map_exits (x : X) {h g w : W} (hh : (x, h) ∈ I) (j : Join h g w) (o : Res 𝔸 (Z × W)) :
    M.ExitsTo (Tree.dagger c x) w o ↔ M.ExitsTo ((f x).bind (Tree.dagger d)) w o :=
  Proofs.map_exits E N m x hh j o

/-- Commute the effectful change of state with least iteration, preserving possible divergence. -/
theorem loop_fusion (x : X) :
    M.Agree (Tree.dagger c x) ((f x).bind (Tree.dagger d)) {h | (x, h) ∈ I} :=
  Proofs.loop_fusion E N m x

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
  {J : Set (X × W)} {Q : Set (Y × W)} {body : X → I.T ((Y ⊕ X) × I.Th)}

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- Completing a turn on both alternatives equals closing its open execution. -/
theorem turn_complete (p : X × I.Th) :
    (loopTurn body p).bind (backMap complete) = Sched.close (I.sch.seqS (Tree.ret p) body) :=
  Proofs.turn_complete p

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- Push closing through the loop to its final exits as an equality of trees. -/
theorem close_iter_turn (p : X × I.Th) :
    Sched.close (I.sch.iterS body p) = Tree.dagger (loopTurn body) p :=
  Proofs.close_iter_turn p

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I) (sq : Supports (↑D : Set 𝔸) Q) (sj : Supports (↑D : Set 𝔸) J)
  (sb : FunSupports (↑D : Set 𝔸) body)
  (localBody : ∀ (π : FinPerm 𝔸) x, Acts (LocalChoice I) (Sched.close (π • body x)))
  (safeBody : ∀ x h, (x, h) ∈ J → ∀ B, D ∪ supp x ⊆ B →
    I.M.Safe {emp} B (body x) h (spawnPost I.M {emp} fun _ => sumPost Q J))

section Child

variable {p : X × I.Th} {h g w : W}

include hW in
/-- Restore the original open safety postcondition under sufficiently many known names. -/
theorem safe_input (hm : (p, h) ∈ residualPost I J) (D : Finset 𝔸) :
    ∃ B, D ⊆ B ∧ I.M.Safe {emp} B (Tree.ret p) h (spawnPost I.M {emp} fun _ => J) :=
  Proofs.safe_input hW hm D

include hW hE in
/-- Completing a residual recovers the main postcondition. -/
theorem complete_triple (sq : Supports (↑D : Set 𝔸) J) (p : X × I.Th) :
    I.M.Triple (complete p) {h | (p, h) ∈ residualPost I J} J :=
  Proofs.complete_triple hE hW sq p

include hI hW progress in
/-- A local draining child either exits to precisely the frame or can diverge. -/
theorem child_progress {t : I.Th} (l : Acts (LocalChoice I) t.1) (dr : Drains I t h)
    (j : Join h g w) : I.M.ExitsTo t.1 w (Res.mk ∅ (PUnit.unit, g)) ∨ I.M.Diverges t.1 w :=
  Proofs.child_progress hI hW progress l dr j

include hE hI hW progress in
/-- When completion cannot diverge it has a unique exit with no private names. -/
theorem complete_unique (hm : (p, h) ∈ residualPost I J) (j : Join h g w)
    (nd : ¬ I.M.Diverges (complete p) w) :
    ∃ y v, I.M.ExitsTo (complete p) w (Res.mk ∅ (y, v)) ∧
      ∀ o, I.M.ExitsTo (complete p) w o → o = Res.mk ∅ (y, v) :=
  Proofs.complete_unique hE hI hW progress hm j nd

end Child

section Simulation

include hE hI hW progress sq sj sb localBody safeBody

/-- Completing the residual defines a loop map on the actual scheduler. -/
theorem spawn_map :
    LoopMap I.M D (loopTurn body) (fun x => Sched.close (body x)) complete
      (residualPost I J) J Q :=
  Proofs.spawn_map hE hI hW progress sq sj sb localBody safeBody

/-- Drain the incoming child and close each round, even with infinitely many back edges. -/
theorem agree_iterS (p : X × I.Th) :
    I.M.Agree (Sched.close (I.sch.iterS body p))
      ((complete p).bind (Tree.dagger fun x => Sched.close (body x)))
      {h | (p, h) ∈ residualPost I J} :=
  Proofs.agree_iterS hE hI hW progress sq sj sb localBody safeBody p

/-- Close each round when the initial pool is empty. -/
theorem agree_iter_empty (x : X) :
    I.M.Agree (Sched.close (I.sch.iterS body (x, Tree.fs 𝔸 (Tree.ret PUnit.unit))))
      (Tree.dagger (fun x => Sched.close (body x)) x) {h | (x, h) ∈ J} :=
  Proofs.agree_iter_empty hE hI hW progress sq sj sb localBody safeBody x

end Simulation

variable {A : S.Ty} {L : LTyR I Γ l} {P : Assn I Γ} {φ : Fx}

include hE hI hW progress in
/-- Closing distributes over iteration of a valid local body. -/
theorem agree_iter_terms {a : STm I (A :: Γ) (.prod l (.arr A))} {U : Assn I (A :: Γ)}
    (v : Tm S .pure Γ A) (n : LocalThreads a)
    (ha : ValidS (.prod L.wk (.arr A (U.ren Ren.wk.lift) φ)) a U) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.iter v a).den γ))
      (Tree.dagger (fun x => Sched.close (a.den (γ, x))) (I.val v γ)) ((U.subst v).sat γ) :=
  Proofs.agree_iter_terms hE hI hW progress v n ha γ

include hE hI hW progress in
/-- The sequential image of every derived region with local, inhale-free leaves. -/
theorem serial_spawn {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) : ClosedAgreement s P :=
  Proofs.serial_spawn hE hI hW progress hW2 hSg hAx d n

/-- Transfer an equation between two images to their closed programs. -/
theorem closed_eq_of_image {s t : STm I Γ l} (hs : ClosedAgreement s P) (ht : ClosedAgreement t P)
    (h : AgreeReg (serialS s) (serialS t) P) (γ : I.env Γ) :
    I.M.Agree (Sched.close (s.den γ)) (Sched.close (t.den γ)) (P.sat γ) :=
  ((hs γ).trans (h γ)).trans (ht γ).symm

include hE hW in
/-- All partial effects of a valid sequential image hold after closing. -/
theorem closed_effect_of_image {s : STm I Γ l} {δ : Fx}
    (hs : ClosedAgreement s P) (h : ValidReg .part L (serialS s) P δ) (γ : I.env Γ) :
    I.M.HoldsL .part δ (supp γ) (Sched.close (s.den γ)) (P.sat γ) (L.post γ) L.fx :=
  HoldsL.of_agree (Machine.withGhost_equivariant hE) hW
    ((holdsL_none_iff (e := L.fx)).mpr (Triple.of_agree (h.typ γ) (hs γ).symm)) (hs γ) (h γ)

variable (a : STm I (.unit :: Γ) (.arr .unit))

/-- An empty-part child can be spawned at every turn of this typed loop. -/
theorem forever_typed {Sg : Specs I} {𝓔 : EffAlg I} {φ : Fx}
    (h : DerS Sg 𝓔 (.arr .unit .emp φ) a .emp) :
    DerS Sg 𝓔 (.arr .unit .emp Fx.one) (spawnForever a) .emp :=
  Proofs.forever_typed a h

/-- Every back edge is immediate. The closed loop is bottom, independently of the child. -/
theorem forever_bot (γ : I.env Γ) : Sched.close ((spawnForever a).den γ) = ⊥ :=
  Proofs.forever_bot a γ

end Silmaril.SSA.SpawnLaws
