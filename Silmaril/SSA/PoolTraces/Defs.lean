module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-! Named traces for Neel Krishnaswami's concurrent SSA semantics.
See `notes/concurrent/model.md` §5.10 of *ssa-v2* and the PoolTraces guide. -/

@[expose] public section

namespace SSA.Pool.PoolTraces

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A single admissible environment move, including its endpoints. -/
structure Letter (E : Env 𝔸 W Fml X) where
  src : E.Q
  made : Finset 𝔸
  learnt : Finset 𝔸
  label : MvLbl 𝔸 W Fml X
  mark : Bool
  dst : E.Q
  legal : E.move src made learnt label mark dst

/-- After the finite prefix, either stop or read an infinite sequence of marked
letters with a finite (possibly empty) word after each. -/
abbrev Tail (E : Env 𝔸 W Fml X) :=
  Option (ℕ → {e : Letter E // e.mark = true} × List (Letter E))

/-- The unread finite word and the next block number are program counters.
Only the current environment state carries live names. -/
structure Cursor (E : Env 𝔸 W Fml X) where
  state : E.Q
  pending : List (Letter E)
  block : ℕ

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

instance : MulAction (FinPerm 𝔸) (Cursor E) where
  smul π v := ⟨π • v.state, v.pending, v.block⟩
  one_smul v := congrArg (fun q => Cursor.mk q v.pending v.block) (one_smul _ v.state)
  mul_smul π ρ v := congrArg (fun q => Cursor.mk q v.pending v.block) (mul_smul π ρ v.state)

/-- Exactly one edge template per position. Its endpoints, name sets and
label are renamed together by a finite permutation fixing the initial names. -/
inductive Read (D : Finset 𝔸) (more : Tail E) :
    Cursor E → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Bool → Cursor E → Prop
  | letter (e : Letter E) (w : List (Letter E)) (n : ℕ) :
      Read D more ⟨e.src, e :: w, n⟩ e.made e.learnt e.label e.mark ⟨e.dst, w, n⟩
  | block (f) (h : more = some f) (n : ℕ) :
      Read D more ⟨(f n).1.val.src, [], n⟩ (f n).1.val.made (f n).1.val.learnt
        (f n).1.val.label true ⟨(f n).1.val.dst, (f n).2, n + 1⟩
  | rename (π : FinPerm 𝔸) (fixes : ∀ a ∈ D, π a = a)
      {v B N l b v'} (h : Read D more v B N l b v') :
      Read D more (π • v) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) b (π • v')

/-- An environment that can only consume the word. Internal steps do not
consume letters. A finite word is finished at an empty cursor. -/
def along (D : Finset 𝔸) (more : Tail E) : Env 𝔸 W Fml X :=
  ⟨Cursor E, fun v => E.part v.state, Read D more⟩

instance (D : Finset 𝔸) (more : Tail E) : MulAction (FinPerm 𝔸) (along D more).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cursor E))

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- Inclusion along completed finite words and infinite marked words. -/
structure Includes (D : Finset 𝔸) (σ τ : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop where
  ends : ∀ (w : List (Letter E)) σf qf,
    Ends M sem (along D (none : Tail E)) D σ ⟨q, w, 0⟩ σf ⟨qf, [], 0⟩ →
    Ends M sem (along D (none : Tail E)) D τ ⟨q, w, 0⟩ σf ⟨qf, [], 0⟩
  covers : ∀ (w : List (Letter E)) qf,
    Covers M sem (along D (none : Tail E)) D σ ⟨q, w, 0⟩ ⟨qf, [], 0⟩ →
    Covers M sem (along D (none : Tail E)) D τ ⟨q, w, 0⟩ ⟨qf, [], 0⟩
  divAt : ∀ (w : List (Letter E)) qf,
    DivAt M sem (along D (none : Tail E)) D σ ⟨q, w, 0⟩ ⟨qf, [], 0⟩ →
    DivAt M sem (along D (none : Tail E)) D τ ⟨q, w, 0⟩ ⟨qf, [], 0⟩
  infs : ∀ (w : List (Letter E)) f,
    Infs M sem (along D (some f : Tail E)) D σ ⟨q, w, 0⟩ →
    Infs M sem (along D (some f : Tail E)) D τ ⟨q, w, 0⟩

/-- The trace test at the same admissible starts as the order of pools. -/
def TraceShows (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    Includes (E := E) M sem D (Cfg.one T t c p o) (Cfg.one T t c' p o) q

/-- Trace refinement includes both safety obligations, also at stop. -/
def TraceLe (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (s : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  M.SafeD sem (fun _ => Set.univ) Sp s c p ∧ M.SafeD sem (fun _ => Set.univ) Sp s c' p ∧
    TraceShows M sem Sp s c c' p

end SSA.Pool.PoolTraces
