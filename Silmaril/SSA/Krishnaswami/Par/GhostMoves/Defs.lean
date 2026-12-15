module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostMoves.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The runs of one action beside an environment (notes/concurrent/proofs-machine.md (A4), (A5))

A run of `a ▹ k` beside an environment is: moves of the environment alone, beside the part the
thread has; the step of `a`, in the frame that the environment has come to; and a run of the
continuation.  This file states that for the four things that a tree shows beside an environment
(model 5.8: it exits, it covers a state, it diverges at a state, it has infinitely many marked
moves), so that a law between small trees can be proved on the steps of its actions.

* `Env.Moves E h D q N q'`: the environment goes from `q` to `q'` alone, beside the part `h`, making
  the names `N`.  A run of `ret x` is such moves (`ARuns.moves_of_ret`, `Env.Moves.runs`).
* `Env.Inf E h D q`: the environment has infinitely many marked moves alone, beside `h`.  Beside it
  every tree has an infinite run (`Env.Inf.ainfs`): the thread need not step.
* `Env.Moves.part`, `Env.Inf.part`: the moves beside `h` are moves beside a part with more room.
* `AOb`: one thing that a tree shows, with the names of the run: `exit`, `cover`, `div`, `inf`.
  `AShow E D c h q ob`: the tree `c` shows `ob`.  `AOb.out` forgets the names that the thread made,
  and `RefNom` is: what one tree shows, the other shows, up to `out` (`refNom_of_show`,
  `RefNom.show`).
* `Env.Idle E h D q ob`: the environment shows `ob` alone, beside `h`: it covers a state by its
  moves, or has infinitely many marked moves.  Every tree shows it (`Env.Idle.show`).
* `AShow.of_op_bind`, `AShow.op_bind`: what `a ▹ k` shows.  Either the action is never done, and
  the environment shows it alone, or the action is done and the continuation shows it.
* `AShow.of_ret`: what `ret z` shows.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-- One thing that a tree shows beside an environment, with the names of the run: a run exits,
with the names `B` of the thread and `N` of the environment, at a result, a part and a state; a run
comes to a state; a run comes to a state and the tree diverges there; a run has infinitely many
marked moves. -/
inductive AOb (𝔸 : Type*) (W : Type*) (Q : Type*) (X : Type*) where
  | exit (B N : Finset 𝔸) (x : X) (h : W) (q : Q)
  | cover (q : Q)
  | div (q : Q)
  | inf

/-- What `RefNom` compares: as `AOb`, with the names of the thread bound in the outcome. -/
inductive AOut (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (W : Type*) (Q : Type*) (X : Type*)
    [Nominal 𝔸 W] [Nominal 𝔸 X] where
  | exit (N : Finset 𝔸) (q : Q) (o : Res 𝔸 (X × W))
  | cover (q : Q)
  | div (q : Q)
  | inf

namespace AOb

variable {𝔸 : Type*} [DecidableEq 𝔸] {W Q X : Type*}

/-- What is shown after a run that made the names `B₀` and `N₀`. -/
def pre (B₀ N₀ : Finset 𝔸) : AOb 𝔸 W Q X → AOb 𝔸 W Q X
  | exit B N x h q => exit (B₀ ∪ B) (N₀ ∪ N) x h q
  | cover q => cover q
  | div q => div q
  | inf => inf

theorem pre_pre (B₀ N₀ B₁ N₁ : Finset 𝔸) (ob : AOb 𝔸 W Q X) :
    (ob.pre B₀ N₀).pre B₁ N₁ = ob.pre (B₁ ∪ B₀) (N₁ ∪ N₀) := by
  cases ob <;> simp [pre, Finset.union_assoc]

theorem pre_congr {B B' N N' : Finset 𝔸} (hB : B = B') (hN : N = N') (ob : AOb 𝔸 W Q X) :
    ob.pre B N = ob.pre B' N' := by
  rw [hB, hN]

theorem pre_empty (ob : AOb 𝔸 W Q X) : ob.pre ∅ ∅ = ob := by
  cases ob <;> simp [pre]

variable [Infinite 𝔸] [Nominal 𝔸 W] [Nominal 𝔸 X]

/-- The names of the thread are bound in the outcome. -/
def out : AOb 𝔸 W Q X → AOut 𝔸 W Q X
  | exit B N x h q => .exit N q (Res.mk B (x, h))
  | cover q => .cover q
  | div q => .div q
  | inf => .inf

/-- The same after moves of the environment, if the same. -/
theorem out_pre_empty {ob ob' : AOb 𝔸 W Q X} (h : ob.out = ob'.out) (N₀ : Finset 𝔸) :
    (ob.pre ∅ N₀).out = (ob'.pre ∅ N₀).out := by
  cases ob <;> cases ob' <;> simp_all [pre, out]

end AOb

section Env

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

/-- Moves of the environment alone, beside the part `h`: each is to a frame that `h` fits, and
makes names that are new. -/
inductive Env.Moves (E : Env 𝔸 W) (h : W) : Finset 𝔸 → E.Q → Finset 𝔸 → E.Q → Prop
  | refl (D : Finset 𝔸) (q : E.Q) : Env.Moves E h D q ∅ q
  | move {D : Finset 𝔸} {w : W} {q q' q'' : E.Q} {N N' : Finset 𝔸} {acc : Bool} :
      E.move q N acc q' → Join h (E.frame q') w → Disjoint N D → Disjoint N (supp h) →
      Env.Moves E h (D ∪ N) q' N' q'' → Env.Moves E h D q (N ∪ N') q''

/-- The environment has infinitely many marked moves alone, beside the part `h`. -/
def Env.Inf (E : Env 𝔸 W) (h : W) (D : Finset 𝔸) (q : E.Q) : Prop :=
  ∃ I : Finset 𝔸 → E.Q → Prop, I D q ∧ ∀ D q, I D q →
    ∃ N q₁ N₀ q₂ w, E.Moves h D q N q₁ ∧ E.move q₁ N₀ true q₂ ∧ Join h (E.frame q₂) w ∧
      Disjoint N₀ (D ∪ N) ∧ Disjoint N₀ (supp h) ∧ I (D ∪ N ∪ N₀) q₂

/-- The environment shows `ob` alone, beside the part `h`: its moves come to a state, or it has
infinitely many marked moves. -/
def Env.Idle (E : Env 𝔸 W) (h : W) (D : Finset 𝔸) (q : E.Q) {X : Type*} :
    AOb 𝔸 W E.Q X → Prop
  | .exit _ _ _ _ _ => False
  | .cover q' => ∃ N, E.Moves h D q N q'
  | .div _ => False
  | .inf => E.Inf h D q

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

/-! ## What a tree shows -/

variable (M) in
/-- The tree `c` shows `ob` beside `E`, from the part `h` and the state `q`. -/
def AShow (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) :
    AOb 𝔸 W E.Q X → Prop
  | .exit B N x h' q'' => M.AExits E D c h q B N x h' q''
  | .cover q' => M.ACovers E D c h q q'
  | .div q' => M.ADivAt E D c h q q'
  | .inf => M.AInfs E D c h q

end Machine

end SSA
