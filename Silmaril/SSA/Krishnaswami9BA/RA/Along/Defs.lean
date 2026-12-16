module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Along.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Code along frames, in an RA machine (notes/concurrent/ra/proofs.md (RA-G))

The SC development has the runs of a tree beside an environment (`Par/Along.lean`, model 5.8): an
environment has states, each with a frame, and moves; a sequence of frames is one.  Here is the same
for a tree at a view in an RA machine `R : Over M Mem`, beside an environment of RA memories, and
its erasure.

* `Over.TStep R V c m B V' c' m'`: a step of the tree `c` at the view `V`: the action at its root, at
  `V`, from the memory `m`; the new names avoid the tree and the view.
* `Over.ARuns R E D V c p q B N V' c' p' q'`: a run of `c` at `V` from the part `p` beside the
  environment `E` of RA frames, as `Machine.ARuns`.  A step is taken from `p_k · g_k` at `V_k` to
  `p_{k+1} · g_k`; a move of `E` is to a frame that the part fits, and its names are new to the part
  and the view.  `Over.asys R E`: the same as a system, as `Machine.asys`.
* `Over.eraseEnv R E`: the environment `E` with its frames erased.  `Over.liftEnv R E₀`: an SC
  environment with the frames `lift (g)`; `eraseEnv_liftEnv`.
* `tstep_erase`: **the step of (RA-G)**.  At a view that is current for the part, for a tree that
  does not fault from the erasure of the part, a step beside any frame erases to a step of the SC
  machine, leaves the frame, the view does not go back and is current for the new part, and the
  tree after does not fault from the erasure of the new part.  `tstep_lift`: an SC step from the
  erased state whose names are new to the view and the memory is the erasure of a step.
* `ARuns.erase`: **(RA-G) (a), (b)**.  A run at a current view of a tree that does not fault from
  the erasure of its part erases to a run of the SC machine, of the same tree, with the same
  names, from the erased part beside the erased environment; the view at the end is not before
  and is current for the part at the end, and the tree at the end does not fault from its erasure.
  `ARuns.safe`: so no step of the run faults, beside any frame.
* `ARuns.lift`: **(RA-G) (c)**.  When the names of the configuration are known (`RKnown`), every
  run of the SC machine from the erased part beside the erased environment is the erasure of a run
  in the RA machine.  `ARuns.lift_frames`: so is every run beside an SC environment with names, from
  the frames `lift (g)`.
* `sim_erase`, `sim_lift`: the two systems simulate each other.
* `Over.AExitsTo`, `Over.ACovers`, `Over.ADivAt`, `Over.AInfs`: what a tree shows at a view beside
  `E`, erased: the erased ends, the states of `E` covered, the divergences, the infinite runs.
  `aExitsTo_iff`, `aCovers_iff`, `aDivAt_iff`, `aInfs_iff`: they are those of the SC machine from
  the erased part beside the erased environment.

The hypothesis on the tree is `¬ M.Faults c (erase p)`: the tree does not fault from the erasure of
its part alone.  Every action of `M` is local (`Over.sc_localAct`), so this is kept by the steps
beside any frame (`Machine.persInv_acts`).  A tree that is safe with the erasure of its part for some
postcondition (`Machine.Safe`, model 5.7) does not fault from it: `not_faults_of_safe`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

/-! ## Steps and runs at a view -/

/-- A step of a tree at a view: the action at the root, at the view, from the memory `m`.  The new
names avoid the tree and the view. -/
def TStep (V : RA.View 𝔸) (c : Tree S.R X) (m : Mem) (B : Finset 𝔸) (V' : RA.View 𝔸)
    (c' : Tree S.R X) (m' : Mem) : Prop :=
  ∃ (a : S.Act) (κ : S.R a → Tree S.R X) (b : S.R a), c = Tree.node a κ ∧
    R.MR.ActStep (⟨a.kind, (a.arg, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' ∧ Avoids B c ∧
    Disjoint B (supp V) ∧ c' = κ b

/-- A run of a tree at a view beside an environment of RA frames, to a configuration.  `B` are
the names of the steps of the tree and `N` those of the moves of the environment. -/
inductive ARuns (E : Env 𝔸 Mem) :
    Finset 𝔸 → RA.View 𝔸 → Tree S.R X → Mem → E.Q → Finset 𝔸 → Finset 𝔸 →
      RA.View 𝔸 → Tree S.R X → Mem → E.Q → Prop
  | refl (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree S.R X) (p : Mem) (q : E.Q) :
      ARuns E D V c p q ∅ ∅ V c p q
  | step {D : Finset 𝔸} {V V' V'' : RA.View 𝔸} {c c' c'' : Tree S.R X} {p p' m m' p'' : Mem}
      {q q'' : E.Q} {B B' N : Finset 𝔸} :
      Join p (E.frame q) m → R.TStep V c m B V' c' m' → Join p' (E.frame q) m' → Disjoint B D →
      ARuns E (D ∪ B) V' c' p' q B' N V'' c'' p'' q'' →
      ARuns E D V c p q (B ∪ B') N V'' c'' p'' q''
  | move {D : Finset 𝔸} {V V'' : RA.View 𝔸} {c c'' : Tree S.R X} {p m p'' : Mem}
      {q q' q'' : E.Q} {B N N' : Finset 𝔸} {acc : Bool} :
      E.move q N acc q' → Join p (E.frame q') m → Disjoint N D → Disjoint N (supp p) →
      Disjoint N (supp V) →
      ARuns E (D ∪ N) V c p q' B N' V'' c'' p'' q'' →
      ARuns E D V c p q B (N ∪ N') V'' c'' p'' q''

/-- The system of a tree at a view beside the environment `E`.  A state has the names known, the
view, the tree, its part, and the state of `E`. -/
def asys (E : Env 𝔸 Mem) : Sys (Finset 𝔸 × RA.View 𝔸 × Tree S.R X × Mem × E.Q) where
  step s s' := ∃ m B m', Join s.2.2.2.1 (E.frame s.2.2.2.2) m ∧
    R.TStep s.2.1 s.2.2.1 m B s'.2.1 s'.2.2.1 m' ∧ Join s'.2.2.2.1 (E.frame s.2.2.2.2) m' ∧
    Disjoint B s.1 ∧ s'.1 = s.1 ∪ B ∧ s'.2.2.2.2 = s.2.2.2.2
  move s acc s' := ∃ N m, E.move s.2.2.2.2 N acc s'.2.2.2.2 ∧
    Join s.2.2.2.1 (E.frame s'.2.2.2.2) m ∧ Disjoint N s.1 ∧ Disjoint N (supp s.2.2.2.1) ∧
    Disjoint N (supp s.2.1) ∧ s'.1 = s.1 ∪ N ∧ s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧
    s'.2.2.2.1 = s.2.2.2.1
  bot s := s.2.2.1 = ⊥

/-- `o` is the erased end of a run at `V` beside `E` that exits, with `E` at `q''` having made the
names `N`. -/
def AExitsTo (E : Env 𝔸 Mem) (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree S.R X) (p : Mem) (q : E.Q)
    (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (X × W)) : Prop :=
  ∃ B V' x p', R.ARuns E D V c p q B N V' (Tree.ret x) p' q'' ∧ o = Res.mk B (x, R.erase p')

/-- A run at `V` beside `E` comes to the state `q'` of `E`. -/
def ACovers (E : Env 𝔸 Mem) (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree S.R X) (p : Mem)
    (q q' : E.Q) : Prop :=
  ∃ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree S.R X) (p' : Mem),
    (R.asys E).Reach (D, V, c, p, q) (D', V', c', p', q')

/-- A run at `V` beside `E` comes to the state `q'` of `E`, and then the tree goes on for ever with
`E` at `q'`, or is `⊥`. -/
def ADivAt (E : Env 𝔸 Mem) (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree S.R X) (p : Mem)
    (q q' : E.Q) : Prop :=
  ∃ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree S.R X) (p' : Mem),
    (R.asys E).Reach (D, V, c, p, q) (D', V', c', p', q') ∧ (R.asys E).Div (D', V', c', p', q')

/-- A run at `V` beside `E` has infinitely many marked moves of `E`. -/
def AInfs (E : Env 𝔸 Mem) (D : Finset 𝔸) (V : RA.View 𝔸) (c : Tree S.R X) (p : Mem) (q : E.Q) :
    Prop :=
  (R.asys E).Inf (D, V, c, p, q)

/-! ## The environment, erased, and an SC environment, lifted -/

/-- The environment `E` of RA frames, with its frames erased. -/
def eraseEnv (E : Env 𝔸 Mem) : Env 𝔸 W where
  Q := E.Q
  frame q := R.erase (E.frame q)
  move := E.move

instance eraseEnvAction (E : Env 𝔸 Mem) [inst : MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) (R.eraseEnv E).Q := inst

/-- An SC environment, with an RA memory over each frame. -/
def liftEnv (E₀ : Env 𝔸 W) : Env 𝔸 Mem where
  Q := E₀.Q
  frame q := R.lift (E₀.frame q)
  move := E₀.move

instance liftEnvAction (E₀ : Env 𝔸 W) [inst : MulAction (FinPerm 𝔸) E₀.Q] :
    MulAction (FinPerm 𝔸) (R.liftEnv E₀).Q := inst

/-- The names of the frames of `E` are names of its states, beyond those in `G`, and a move invents
no name.  An environment with names is one (`Env.Named.namesIn`), and so is an SC environment with
names with the frames `lift (g)` (`liftEnv_namesIn`). -/
structure NamesIn (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) : Prop where
  frame : ∀ (s : Finset 𝔸) (q : E.Q), G ⊆ s → Supports (↑s : Set 𝔸) q → supp (E.frame q) ⊆ s
  made : ∀ (s : Finset 𝔸) q N acc q', G ⊆ s → Supports (↑s : Set 𝔸) q → E.move q N acc q' →
    Supports (↑(s ∪ N) : Set 𝔸) q'

/-- The names of a configuration at a view beside `E` are in `G`: those of the tree, the view, the
part and the state of `E`. -/
structure RKnown (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (V : RA.View 𝔸)
    (c : Tree S.R X) (p : Mem) (q : E.Q) : Prop where
  env : NamesIn E G
  tree : Supports (↑G : Set 𝔸) c
  view : supp V ⊆ G
  part : supp p ⊆ G
  state : Supports (↑G : Set 𝔸) q

variable {R}

/-! ## (RA-G) (a), (b): a run erases -/

section Erase

variable {E : Env 𝔸 Mem}

/-- The relation of a state of the RA system to its erasure: the view is current for the part,
and the tree does not fault from the erasure of the part. -/
def ERel (R : Over M Mem) (E : Env 𝔸 Mem) (s : Finset 𝔸 × RA.View 𝔸 × Tree S.R X × Mem × E.Q)
    (t : Finset 𝔸 × Tree S.R X × W × (R.eraseEnv E).Q) : Prop :=
  t = (s.1, s.2.2.1, R.erase s.2.2.2.1, s.2.2.2.2) ∧ R.Cur s.2.1 s.2.2.2.1 ∧
    ¬ M.Faults s.2.2.1 (R.erase s.2.2.2.1)

end Erase

/-! ## (RA-G) (c): a run of the SC machine is the erasure of a run -/

section Lift

variable {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q]

/-- The relation of a state of the SC system beside the erased environment to a state of the RA
system: it is its erasure, and the names of the RA state are known. -/
def LRel (R : Over M Mem) (E : Env 𝔸 Mem) [MulAction (FinPerm 𝔸) E.Q]
    (t : Finset 𝔸 × Tree S.R X × W × (R.eraseEnv E).Q)
    (s : Finset 𝔸 × RA.View 𝔸 × Tree S.R X × Mem × E.Q) : Prop :=
  ERel R E s t ∧ RKnown E s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

end Lift

end Over

end RAV

end SSA
