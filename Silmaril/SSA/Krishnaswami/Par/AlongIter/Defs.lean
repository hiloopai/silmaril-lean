module

public import Silmaril.SSA.Krishnaswami.Par.AlongSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≈_∥` and loops ((A3) (c) of notes/concurrent/proofs-machine.md)

A run of `c† x` beside an environment does not show its rounds: a round that takes no step and
sees no move leaves nothing.  This file describes the runs of `c† x` by the runs of the rounds,
as `Run/Rounds.lean` does in one frame that stands still.

For a tree `e : T (Y + X)`, what remains of the current round, with `e ; [ret, c†]` written `res e`:

* `ARExits c E D e`: a run of `e`, then of rounds `c x₁`, `c x₂`, …, the last of which exits the
  loop.  `AExits.rounds`: a run of `res e` that exits is one.
* `ARRuns c E D e`: the same, to a configuration of the loop.  `ARuns.rounds`.
* `ALoopDiv c E.still D x`: with the environment at one state, the rounds from `x` go on for
  ever, or one of them diverges.  `ADiv.rounds`, `ALoopDiv.div`: these are the divergences of
  `c† x` at a state.  Infinitely many rounds that take no step are `⊥`, by `Tree.dagger_ne_bot`.
* `rsys c E`: the rounds as a system.  A move is a round that exits to the next; it is marked
  if the environment made a marked move in it, which the environment `E.flag` records.
  `AInfs.rounds`, `rsys_inf`, `ATerm.infs`: the infinite runs of `c† x` are the infinite runs of
  rounds, and the runs of rounds to a round that has an infinite run or exits the loop to one.
* `AExits.agree`: an exit of a tree is an exit of a tree that agrees with it, with other names.
  `ARExits.agree`, `ALoopDiv.agree`, `ARRuns.agree_covers`, `ARRuns.agree_divAt`, `rsys_agree`,
  `ATerm.agree`: each round is replaced by a round of the other body.
* `AgreeNom.dagger`: (A3) (c).  If the bodies agree at the parts of an invariant that the
  rounds keep, the loops agree there.

After a round is replaced, the names known are not the same: the two rounds may forget
different names.  The rounds that follow are renamed (`AExits.rename`, `ALoopDiv.smul`,
`rsys_smul`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Env

variable {𝔸 : Type*} [DecidableEq 𝔸] {W : Type*} [NomSepAlg 𝔸 W]

/-- The environment `E` with a flag in its state: whether a move was marked. -/
def flag (E : Env 𝔸 W) : Env 𝔸 W where
  Q := E.Q × Bool
  frame q := E.frame q.1
  move q N acc q' := E.move q.1 N acc q'.1 ∧ q'.2 = (q.2 || acc)

/-- A state of `E.flag`. -/
@[reducible] def withFlag (E : Env 𝔸 W) (q : E.Q) (b : Bool) : E.flag.Q := (q, b)

/-- The permutations act on the state and leave the flag. -/
instance flagAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.flag.Q where
  smul π q := ((π • (q : E.Q × Bool).1, (q : E.Q × Bool).2) : E.Q × Bool)
  one_smul q := Prod.ext (one_smul (FinPerm 𝔸) (q : E.Q × Bool).1) rfl
  mul_smul π σ q := Prod.ext (mul_smul π σ (q : E.Q × Bool).1) rfl

omit [DecidableEq 𝔸] [NomSepAlg 𝔸 W] in
theorem flag_smul (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (π : FinPerm 𝔸) (q : E.Q)
    (b : Bool) : π • E.withFlag q b = E.withFlag (π • q) b :=
  rfl

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A run of `e`, then of rounds of `c`, beside `E`, that exits the loop with `y`. -/
inductive ARExits (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) :
    Finset 𝔸 → Tree S.R (Y ⊕ X) → W → E.Q → Finset 𝔸 → Finset 𝔸 → Y → W → E.Q → Prop
  | done {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸}
      {y : Y} : M.AExits E D e h q B N (Sum.inl y) h' q'' → ARExits c E D e h q B N y h' q''
  | next {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h₁ h' : W} {q q₁ q'' : E.Q}
      {B₁ N₁ B₂ N₂ : Finset 𝔸} {x' : X} {y : Y} :
      M.AExits E D e h q B₁ N₁ (Sum.inr x') h₁ q₁ →
      ARExits c E (D ∪ B₁ ∪ N₁) (c x') h₁ q₁ B₂ N₂ y h' q'' →
      ARExits c E D e h q (B₁ ∪ B₂) (N₁ ∪ N₂) y h' q''

/-- A run of `e`, then of rounds of `c`, beside `E`, to a configuration of the loop: the
last round has not ended, and what remains of it is `e'`. -/
inductive ARRuns (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) :
    Finset 𝔸 → Tree S.R (Y ⊕ X) → W → E.Q → Finset 𝔸 → Finset 𝔸 → Tree S.R Y → W → E.Q → Prop
  | here {D : Finset 𝔸} {e e' : Tree S.R (Y ⊕ X)} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} :
      M.ARuns E D e h q B N e' h' q' →
      ARRuns c E D e h q B N (Tree.bind e' (Sum.elim Tree.ret (Tree.dagger c))) h' q'
  | next {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h₁ h' : W} {q q₁ q' : E.Q}
      {B₁ N₁ B₂ N₂ : Finset 𝔸} {x' : X} :
      M.AExits E D e h q B₁ N₁ (Sum.inr x') h₁ q₁ →
      ARRuns c E (D ∪ B₁ ∪ N₁) (c x') h₁ q₁ B₂ N₂ t' h' q' →
      ARRuns c E D e h q (B₁ ∪ B₂) (N₁ ∪ N₂) t' h' q'

/-- The rounds of a loop beside `E`, as a system.  A state is the names known, the state of
the loop, the part and the state of `E`, at the head of a round.  A move is a round that exits
to the next; it is marked if the environment made a marked move in it. -/
def rsys (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) : Sys (Finset 𝔸 × X × W × E.Q) where
  step _ _ := False
  move u b u' := ∃ B N, M.AExits E.flag u.1 (c u.2.1) u.2.2.1 ((u.2.2.2, false) : E.Q × Bool) B N
    (Sum.inr u'.2.1) u'.2.2.1 ((u'.2.2.2, b) : E.Q × Bool) ∧ u'.1 = u.1 ∪ B ∪ N
  bot _ := False

/-- A round with an infinite run, or one that exits the loop to an infinite run of the
environment. -/
def ATerm (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) (u : Finset 𝔸 × X × W × E.Q) : Prop :=
  M.AInfs E u.1 (c u.2.1) u.2.2.1 u.2.2.2 ∨
    ∃ B N y h' q', M.AExits E u.1 (c u.2.1) u.2.2.1 u.2.2.2 B N (Sum.inl y) h' q' ∧
      M.AInfs E (u.1 ∪ B ∪ N) (Tree.ret y : Tree S.R Y) h' q'

/-- The rounds of `c` from `x`, beside `E`, do not end: one of them diverges, or each exits
to the next.  The greatest such set. -/
def ALoopDiv (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) (D : Finset 𝔸) (x : X) (h : W)
    (q : E.Q) : Prop :=
  ∃ 𝓓 : Finset 𝔸 → X → W → E.Q → Prop, 𝓓 D x h q ∧ ∀ D x h q, 𝓓 D x h q →
    M.ADiv E D (c x) h q ∨ ∃ B N x' h' q', M.AExits E D (c x) h q B N (Sum.inr x') h' q' ∧
      𝓓 (D ∪ B ∪ N) x' h' q'

/-- `e` diverges, or exits to a state of the loop from which the rounds do not end. -/
def ARDiv (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W) (D : Finset 𝔸) (e : Tree S.R (Y ⊕ X))
    (h : W) (q : E.Q) : Prop :=
  M.ADiv E D e h q ∨ ∃ B N x' h' q', M.AExits E D e h q B N (Sum.inr x') h' q' ∧
    M.ALoopDiv c E (D ∪ B ∪ N) x' h' q'

end Machine

end SSA
