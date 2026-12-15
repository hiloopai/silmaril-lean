module

public import Silmaril.SSA.Krishnaswami.Par.Triple.Thms
public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Along.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs beside an environment, and a congruence for `par` (notes/concurrent/model.md 5.8)

* `Env`: an environment.  It has states, each with a frame, and moves; a move makes some
  names, and it is marked or not.  A sequence of frames is an environment with one move from each
  state.
* `AExits E`: a run of a thread beside the environment `E` that exits.  A step of the thread
  is a step in the frame of the state of `E`; a move of `E` needs the part of the thread to be
  compatible with the next frame.  `ARuns E`: a run to any configuration.
* `asys E`: the tree beside `E`, as a system of `Run/Sys.lean`: the steps of the tree, the moves of
  `E`, and the states whose tree is `⊥`.  `ARuns.reach`, `ARuns.of_reach`: its finite runs are `ARuns`.
* `Env.Fits E h q`: the frame of the state `q` fits the part `h`: `h · E.frame q` is defined.  A run
  beside an environment starts at such a state, and every configuration it reaches is one
  (`AExits.fits`).
* What a tree shows beside `E`, as a pool does (`Thread/PoolEnv.lean`):
  `AExitsTo` (`E`): a run exits, with `E` at a state `q'`.
  `ACovers` (`A`, finite): a run comes to the state `q'` of `E`.
  `ADivAt` (`D`): a run comes to `q'`, and then the tree goes on for ever with `E` at `q'`, or is `⊥`.
  `ADiv` is the second half: the tree goes on for ever with `E` at one state, or comes to `⊥`.
  `AInfs` (`A`, infinite): a run has infinitely many marked moves of `E`.
* `AgreeAlong c c' h`: `c` and `c'` show the same, from `h`, beside every environment, from every
  state of it whose frame fits `h`.  This is `≈_∥` on `{h}`.
* `threadEnv u`: the environment that a thread is to the other: its states are the
  configurations of the thread alone, the frame is its part with `u`.  Every move is marked.
* `PExits.along`, `AExits.pool`: a run of a pool that exits is a run of its first thread beside the
  second, and conversely.
* `PDiv.shows`, `PDiv.of_divAt`, `PDiv.of_covers`, `PDiv.of_infs`: a pool diverges if and only if
  its first thread diverges at a state of the second, or comes to a state at which the second is
  `⊥`, or goes beside infinitely many steps of the second.
* `par_congr_along`: if `AgreeAlong c₁ c₁' h₁` then `c₁ ∥ c₂` and `c₁' ∥ c₂` have the same
  outcomes and diverge together, from `h₁ · h₂ · u`.  Both threads may inhale.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-- An environment: what the rest of a pool is to one thread. -/
structure Env (𝔸 : Type*) (W : Type u) where
  /-- its states -/
  Q : Type u
  /-- the frame at a state -/
  frame : Q → W
  /-- a move, with the names it makes; `true` if it is marked -/
  move : Q → Finset 𝔸 → Bool → Q → Prop

/-- The frame of the state `q` fits the part `h`: `h · E.frame q` is defined.  A run beside
an environment starts at such a state (model 5.8, "with `g₀` fitting `h`"): from another
state `ret` exits and no tree has a step, so no tree that steps would agree with `ret`. -/
def Env.Fits {𝔸 : Type*} {W : Type u} [SepAlg W] (E : Env 𝔸 W) (h : W) (q : E.Q) : Prop :=
  ∃ w, Join h (E.frame q) w

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A run of a thread beside an environment, to an exit.  `B` are the names of the steps of
the thread and `N` those of the moves of the environment. -/
inductive AExits (E : Env 𝔸 W) :
    Finset 𝔸 → Tree S.R X → W → E.Q → Finset 𝔸 → Finset 𝔸 → X → W → E.Q → Prop
  | ret (D : Finset 𝔸) (x : X) (h : W) (q : E.Q) : AExits E D (Tree.ret x) h q ∅ ∅ x h q
  | step {D : Finset 𝔸} {c c' : Tree S.R X} {h h' w w' h'' : W} {q q'' : E.Q}
      {B B' N : Finset 𝔸} {x : X} :
      Join h (E.frame q) w → M.Step c w B c' w' → Join h' (E.frame q) w' → Disjoint B D →
      AExits E (D ∪ B) c' h' q B' N x h'' q'' → AExits E D c h q (B ∪ B') N x h'' q''
  | move {D : Finset 𝔸} {c : Tree S.R X} {h w h'' : W} {q q' q'' : E.Q}
      {B N N' : Finset 𝔸} {x : X} {acc : Bool} :
      E.move q N acc q' → Join h (E.frame q') w → Disjoint N D → Disjoint N (supp h) →
      AExits E (D ∪ N) c h q' B N' x h'' q'' → AExits E D c h q B (N ∪ N') x h'' q''

/-- A run of a thread beside an environment, to a configuration.  `B` are the names of the
steps of the thread and `N` those of the moves of the environment. -/
inductive ARuns (E : Env 𝔸 W) :
    Finset 𝔸 → Tree S.R X → W → E.Q → Finset 𝔸 → Finset 𝔸 → Tree S.R X → W → E.Q → Prop
  | refl (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) : ARuns E D c h q ∅ ∅ c h q
  | step {D : Finset 𝔸} {c c' c'' : Tree S.R X} {h h' w w' h'' : W} {q q'' : E.Q}
      {B B' N : Finset 𝔸} :
      Join h (E.frame q) w → M.Step c w B c' w' → Join h' (E.frame q) w' → Disjoint B D →
      ARuns E (D ∪ B) c' h' q B' N c'' h'' q'' → ARuns E D c h q (B ∪ B') N c'' h'' q''
  | move {D : Finset 𝔸} {c c'' : Tree S.R X} {h w h'' : W} {q q' q'' : E.Q}
      {B N N' : Finset 𝔸} {acc : Bool} :
      E.move q N acc q' → Join h (E.frame q') w → Disjoint N D → Disjoint N (supp h) →
      ARuns E (D ∪ N) c h q' B N' c'' h'' q'' → ARuns E D c h q B (N ∪ N') c'' h'' q''

/-- The system of a tree beside the environment `E`.  A state has the names known, the tree, its
part, and the state of `E`.  A step is a step of the tree in the frame of the state; a move is a
move of `E` to a frame that the part fits; a state is at `⊥` if its tree is. -/
def asys (E : Env 𝔸 W) : Sys (Finset 𝔸 × Tree S.R X × W × E.Q) where
  step s s' := ∃ w B w', Join s.2.2.1 (E.frame s.2.2.2) w ∧ M.Step s.2.1 w B s'.2.1 w' ∧
    Join s'.2.2.1 (E.frame s.2.2.2) w' ∧ Disjoint B s.1 ∧ s'.1 = s.1 ∪ B ∧ s'.2.2.2 = s.2.2.2
  move s acc s' := ∃ N w, E.move s.2.2.2 N acc s'.2.2.2 ∧ Join s.2.2.1 (E.frame s'.2.2.2) w ∧
    Disjoint N s.1 ∧ Disjoint N (supp s.2.2.1) ∧ s'.1 = s.1 ∪ N ∧ s'.2.1 = s.2.1 ∧
    s'.2.2.1 = s.2.2.1
  bot s := s.2.1 = ⊥

/-- The tree goes on for ever with `E` at the state `q`, or comes to `⊥` there. -/
def ADiv (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) : Prop :=
  (M.asys E).Div (D, c, h, q)

/-- `o` is the outcome of a run beside `E` that exits, with `E` at `q''` having made the names `N`. -/
def AExitsTo (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) (N : Finset 𝔸)
    (q'' : E.Q) (o : Res 𝔸 (X × W)) : Prop :=
  ∃ B x h', M.AExits E D c h q B N x h' q'' ∧ o = Res.mk B (x, h')

/-- `A`, for a finite trace: a run beside `E` comes to the state `q'` of `E`. -/
def ACovers (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q q' : E.Q) : Prop :=
  ∃ (D' : Finset 𝔸) (c' : Tree S.R X) (h' : W), (M.asys E).Reach (D, c, h, q) (D', c', h', q')

/-- `D`: a run beside `E` comes to the state `q'` of `E`, and then the tree goes on for ever with
`E` at `q'`, or is `⊥`. -/
def ADivAt (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q q' : E.Q) : Prop :=
  ∃ (D' : Finset 𝔸) (c' : Tree S.R X) (h' : W),
    (M.asys E).Reach (D, c, h, q) (D', c', h', q') ∧ M.ADiv E D' c' h' q'

/-- `A`, for an infinite trace: a run beside `E` has infinitely many marked moves of `E`. -/
def AInfs (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) : Prop :=
  (M.asys E).Inf (D, c, h, q)

/-- `c ≈_∥ c'` on `{h}`: beside every environment, from every state of it whose frame fits
`h`, the two trees show the same. -/
structure AgreeAlong (c c' : Tree S.R X) (h : W) : Prop where
  /-- `E` -/
  exits : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ (N : Finset 𝔸) (q'' : E.Q)
    (o : Res 𝔸 (X × W)), M.AExitsTo E D c h q N q'' o ↔ M.AExitsTo E D c' h q N q'' o
  /-- `A`, for a finite trace -/
  covers : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ q' : E.Q,
    (M.ACovers E D c h q q' ↔ M.ACovers E D c' h q q')
  /-- `D` -/
  divAt : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ q' : E.Q,
    (M.ADivAt E D c h q q' ↔ M.ADivAt E D c' h q q')
  /-- `A`, for an infinite trace -/
  infs : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q →
    (M.AInfs E D c h q ↔ M.AInfs E D c' h q)

/-- A thread, as the environment of another: its configurations alone, with the frame
`k · u` at the part `k`.  Every move is marked: an infinite run of the pool with infinitely many
steps of this thread is seen. -/
abbrev threadEnv (u : W) (Y : Type u) [Nominal 𝔸 Y] : Env 𝔸 W where
  Q := Tree S.R Y × W × W
  frame q := q.2.2
  move q N _ q' := M.Step q.1 q.2.1 N q'.1 q'.2.1 ∧ Join q'.2.1 u q'.2.2 ∧ Disjoint N (supp u)

variable {M}

/-! ## A pool that diverges -/

section Pool

variable (M) in
/-- The pool of a thread and of the thread that is its environment, as a system with steps of two
kinds: the steps of the first thread, and those of the second, which are the moves of the
environment. -/
def tsys (X : Type u) [Nominal 𝔸 X] (u : W) (Y : Type u) [Nominal 𝔸 Y] :
    Sys3 (Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q) where
  a := (M.asys (M.threadEnv u Y)).step
  b s s' := (M.asys (M.threadEnv u Y)).move s true s'
  m _ _ _ := False
  bot₁ s := s.2.1 = ⊥
  bot₂ s := s.2.2.2.1 = ⊥

end Pool

end Machine

end SSA
