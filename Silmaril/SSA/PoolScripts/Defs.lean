module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.PoolTraces.Defs

/-!
# Scripts of SC pool runs

Silmaril definitions for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, Unif at the pool (T1–3).
-/

@[expose] public section
namespace SSA.PoolScripts

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

/-- One move as seen by the selected pool. A sibling step has `outside = none`.
An ambient move retains its original mark, even when the projected label is quiet. -/
structure Line (A W F X : Type u) where
  made : Finset A
  learnt : Finset A
  label : MvLbl A W F X
  outside : Option Bool

/-- The frame before each move and the move template. A finite script disables
the positions beyond its word. No sibling tree or hidden state is stored. -/
structure Script (A W F X : Type u) where
  frame : ℕ → Part A W F
  line : ℕ → Line A W F X
  active : ℕ → Prop

/-- The names the observer can have acquired. The scheduler's learnt set
is deliberately absent. It can contain names private to the pool. -/
noncomputable def Script.seen (w : Script A W F X) (D : Finset A) : ℕ → Finset A
  | 0 => D
  | i+1 => w.seen D i ∪ (w.line i).made ∪ (w.line i).label.given

/-- Explicit no-invention test on the visible part and label of each move. -/
structure Visible (w : Script A W F X) (D : Finset A) : Prop where
  initial : Supports (↑D : Set A) (w.frame 0)
  known : ∀ i, w.active i → (w.line i).made ⊆ (w.line i).learnt
  fresh : ∀ i, w.active i → (w.line i).label.made ⊆ (w.line i).made
  part : ∀ i, w.active i → Supports (↑(w.seen D (i+1)) : Set A) (w.frame (i+1))
  label : ∀ i, w.active i → Supports (↑(w.seen D (i+1)) : Set A) (w.line i).label

/-- Keys of the map are positions in the template. Only its values are live names. -/
structure Cursor (A W F : Type u) where
  pos : ℕ
  part : Part A W F
  image : A → Option A

instance : MulAction (FinPerm A) (Cursor A W F) where
  smul π v := ⟨v.pos, π • v.part, fun a => π • v.image a⟩
  one_smul v := congrArg₂ (Cursor.mk v.pos) (one_smul _ _) (funext fun _ => one_smul _ _)
  mul_smul π ρ v :=
    congrArg₂ (Cursor.mk v.pos) (mul_smul π ρ _) (funext fun _ => mul_smul π ρ _)

/-- The literal position before renaming any names. -/
noncomputable def Script.atPos (w : Script A W F X) (D : Finset A) (i : ℕ) : Cursor A W F :=
  ⟨i, w.frame i, fun a => if a ∈ w.seen D i then some a else none⟩

/-- One template per position, with a common renaming for the two endpoints
and the event. Every read is marked, even a sibling action. -/
inductive Read (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) :
    Cursor A W F → Finset A → Finset A → MvLbl A W F X → Bool → Cursor A W F → Prop
  | mk (i : ℕ) (π : FinPerm A) (live : w.active i) (ok : allow π) :
      Read w D allow (π • w.atPos D i) ((w.line i).made.map π.toEmbedding)
        ((w.line i).learnt.map π.toEmbedding) (π • (w.line i).label) true (π • w.atPos D (i+1))

/-- Test the script in Krishnaswami's actual pool semantics. -/
def Script.env (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) : Pool.Env A W F X :=
  ⟨Cursor A W F, Cursor.part, Read w D allow⟩

instance (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) :
    MulAction (FinPerm A) (w.env D allow).Q :=
  inferInstanceAs (MulAction (FinPerm A) (Cursor A W F))

/-- Exact replay, with no change of names. -/
abbrev Script.literal (w : Script A W F X) (D : Finset A) := w.env D (· = 1)

/-- Equivariant test for the order on runs. -/
abbrev Script.test (w : Script A W F X) (D : Finset A) := w.env D (fun π => ∀ a ∈ D, π a = a)


variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Change names in one template. The ambient mark does not change. -/
def Line.rename (e : Line A W F X) (π : FinPerm A) : Line A W F X :=
  ⟨e.made.map π.toEmbedding, e.learnt.map π.toEmbedding, π • e.label, e.outside⟩

/-- Pool and scheduler knowledge. The environment state is supplied separately. -/
abbrev Core (A : Type u) (S : ActSig.{u}) (W F X : Type u) := Finset A × Cfg A S W F X

/-- Install an environment state beside the pool. -/
def Core.withEnv {Q : Type u} (s : Core A S W F X) (q : Q) := (s.1, s.2, q)

/-- An arbitrary finite stretch of selected-pool steps beside one unchanged part. -/
def Steps (M : Machine A S W) (sem : F → Set (Part A W F)) (g : Part A W F)
    (s t : Core A S W F X) : Prop :=
  Relation.ReflTransGen (fun x y : Core A S W F X =>
    EStep M sem id (x.withEnv g) (y.withEnv g)) s t

/-- One visible letter after zero or more selected steps. This retains the
two fits, the exact label, name freshness and the scheduler's actual update. -/
def Pass (M : Machine A S W) (sem : F → Set (Part A W F)) (s : Core A S W F X)
    (g : Part A W F) (e : Line A W F X) (t : Core A S W F X) (g' : Part A W F) : Prop :=
  ∃ r z, Steps M sem g s r ∧ FitsAt sem r.2 g z ∧ Move sem r.2 g e.label t.2 g' ∧
    Fits sem t.2 g' ∧ Disjoint e.made (r.1 ∪ supp z.1) ∧ t.1 = r.1 ∪ e.learnt ∪ supp z.1

/-- Consistent renamings and pool states on a finite word or an infinite stream.
Each next renaming agrees with the previous one on the current cursor. -/
structure Play (M : Machine A S W) (sem : F → Set (Part A W F)) (w : Script A W F X)
    (D : Finset A) (allow : FinPerm A → Prop) (xs : ℕ → Core A S W F X)
    (π : ℕ → FinPerm A) : Prop where
  start : π 0 = 1
  allowed : ∀ i, w.active i → allow (π (i+1))
  glue : ∀ i, w.active i → π i • w.atPos D i = π (i+1) • w.atPos D i
  pass : ∀ i, w.active i → Pass M sem (xs i) (π i • w.frame i) ((w.line i).rename (π (i+1)))
    (xs (i+1)) (π (i+1) • w.frame (i+1))

/-- The private witnesses that justify the script's events, kept *outside*
the tester. The selected pool owns the shared table. -/
abbrev Side (S : ActSig.{u}) (E : Pool.Env A W F X) := Cfg A S W F X × Part A W F × E.Q

/-- A classified side event. Taking a sibling's outbox entry is a quiet
ambient event via `BsEnv.take`. -/
def Source (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (x : Side S E) (e : Line A W F X) (y : Side S E) : Prop :=
  match e.outside with
  | none => BsThr M sem E x e.made e.learnt e.label y
  | some b => BsEnv sem E x e.made e.learnt e.label b y

/-- Replay evidence for a sibling and the outside environment. No selected
tree, selected steps or selected part occur in this certificate. -/
structure Backing (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (w : Script A W F X) (q : ℕ → Side S E) : Prop where
  frame : ∀ i, (q i).2.1 = w.frame i
  source : ∀ i, w.active i → Source M sem E (q i) (w.line i) (q (i+1))

/-- Infinitely many *ambient* marks. Script marks on siblings do not count. -/
def Script.marked (w : Script A W F X) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ w.active j ∧ (w.line j).outside = some true

/-- The literal script of a two-pool run. Between positions the selected
pool may take arbitrarily many steps. -/
structure Recording (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (w : Script A W F X) (xs : ℕ → Core A S W F X) (q : ℕ → Side S E) : Prop
    extends Backing M sem E w q where
  pass : ∀ i, w.active i → Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1))

/-- A script in the names of a particular play. -/
def Script.relabel (w : Script A W F X) (ps : ℕ → FinPerm A) : Script A W F X :=
  ⟨fun i => ps i • w.frame i, fun i => (w.line i).rename (ps (i+1)), w.active⟩

/-- The two state spaces of the author's side-by-side construction. -/
abbrev Whole (S : ActSig.{u}) (E : Pool.Env A W F X) := Finset A × Cfg A S W F X × E.Q
abbrev Apart (S : ActSig.{u}) (E : Pool.Env A W F X) := Finset A × Cfg A S W F X × Side S E

/-- A finite cut, including the last stretch after the final read. -/
def Word (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (v v' : Apart S E) (w : Script A W F X) (n : ℕ) : Prop :=
  ∃ xs q t, Recording M sem E w xs q ∧ (∀ i, w.active i ↔ i < n) ∧
    (xs 0).withEnv (q 0) = v ∧ Steps M sem (w.frame n) (xs n) t ∧ t.withEnv (q n) = v'

/-- One coherent infinite cut. Progress of the *original* environment
is a separate property, `Script.marked`. -/
def Stream (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (v : Apart S E) (w : Script A W F X) : Prop :=
  ∃ xs q, Recording M sem E w xs q ∧ (∀ i, w.active i) ∧ (xs 0).withEnv (q 0) = v

/-- An ambient label passes through unchanged, except that taking a
sibling's result appears quiet on the selected side. -/
def Projects (l projected : MvLbl A W F X) : Prop :=
  l = projected ∨ (projected = .quiet ∧ ∃ s x p o, l = .cont s x p o)

/-- A segment of a whole-pool run. In the sibling case the last step
is compulsory. Otherwise the last move has the original external mark. -/
def Joined (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (u : Whole S E) (e : Line A W F X) (v : Whole S E) : Prop :=
  ∃ r, (sys M sem E).SReach u r ∧ match e.outside with
    | none => (sys M sem E).step r v
    | some b => EMove sem E.part (fun q B N l q' =>
        E.move q B N l b q' ∧ B = e.made ∧ N = e.learnt ∧ Projects l e.label) r v

/-- No outside moves. Either finitely many sibling steps suffice to
reach selected divergence or sibling bottom, or siblings step infinitely often. -/
def Divergent (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (v : Apart S E) : Prop :=
  (∃ v' w n, Word M sem E v v' w n ∧ (∀ i < n, (w.line i).outside = none) ∧
    (((W3 M sem E).apart fun _ => False).Div v' ∨ v'.2.2.1.AtBot)) ∨
  ∃ w, Stream M sem E v w ∧ ∀ i, (w.line i).outside = none

/-- Finite observations of the *selected* pool at the last cursor. -/
inductive Finish (A : Type u) (S : ActSig.{u}) (W F X : Type u)
  | cover
  | ended (last : Cfg A S W F X)
  | diverges
  | stuck

/-- Stuck here is local to the specified environment. A finished script
disables its next move even if the real sibling could still run. -/
def Finish.holds (f : Finish A S W F X) (M : Machine A S W)
    (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) (s : Whole S E) : Prop :=
  match f with
  | .cover => True
  | .ended last => last.pool.dom = ∅ ∧ s.2.1 = last
  | .diverges => (sys M sem E).Div s
  | .stuck => s.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead s

/-- Select entries by id. The predicate is used only at the cut.
Subsequent forks stay with the pool that took the step. -/
def mask {Y : Type u} (keep : A → Bool) (m : FMap A Y) : FMap A Y :=
  ⟨m.dom.filter (fun a => keep a = true), fun a => if keep a then m.val a else none, by
    intro a
    by_cases h : keep a = true <;> simp [h, m.hdom]⟩

/-- The selected initial threads, results and run tokens, with the shared table. -/
def select (keep : A → Bool) (σ : Cfg A S W F X) : Cfg A S W F X :=
  ⟨σ.toTbl, mask keep σ.pool, mask keep σ.tok, mask keep σ.out, emp⟩

/-- The complementary initial threads, results and tokens, with the rest. -/
def others (keep : A → Bool) (σ : Cfg A S W F X) : Cfg A S W F X :=
  ⟨Tbl.nil, mask (!keep ·) σ.pool, mask (!keep ·) σ.tok, mask (!keep ·) σ.out, σ.rest⟩

/-- Preserve a prescribed outside letter, including both endpoints, even
if the selected pool sees it as quiet. `none` describes a pool tick. -/
def gate (E : Pool.Env A W F X) (l : Option (PoolTraces.Letter E)) : Pool.Env A W F X :=
  ⟨E.Q, E.part, fun q B N a b q' =>
    ∃ e, l = some e ∧ q = e.src ∧ B = e.made ∧ N = e.learnt ∧
      a = e.label ∧ b = e.mark ∧ q' = e.dst⟩

/-- An actual tick with a prescribed outside event. -/
def Tick (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (u : Whole S E) (l : Option (PoolTraces.Letter E)) (u' : Whole S E) : Prop :=
  match l with
  | none => (sys M sem E).step u u'
  | some e => (sys M sem (gate E l)).move u e.mark u'

/-- Reading of the same tick from a selected pool. -/
def CutTick (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (v : Apart S E) (l : Option (PoolTraces.Letter E)) (v' : Apart S E) : Prop :=
  match l with
  | none => (W3 M sem E).joined.step v v'
  | some e => (W3 M sem (gate E l)).m v e.mark v'

/-- A stretch of selected steps ending at a cut boundary. Here `none`
requires a sibling step, so every boundary corresponds to a visible move. -/
def Boundary (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (v : Apart S E) (l : Option (PoolTraces.Letter E)) (v' : Apart S E) : Prop :=
  ∃ r, Relation.ReflTransGen (W3 M sem E).a v r ∧
    match l with
    | none => (W3 M sem E).b r v'
    | some e => (W3 M sem (gate E l)).m r e.mark v'

/-- Full outside letters backing a script. The witness is indexed by
visible moves, independent of the selected pool's internal schedule. -/
def Prescribed (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (w : Script A W F X) (q : ℕ → Side S E) (events : ℕ → Option (PoolTraces.Letter E)) : Prop :=
  ∀ i, w.active i → (w.line i).outside = (events i).map PoolTraces.Letter.mark ∧
    Source M sem (gate E (events i)) (q i) (w.line i) (q (i+1))

/-- One common renaming of an entire prescribed outside letter. -/
def Image {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] (π : FinPerm A) :
    Option (PoolTraces.Letter E) → Option (PoolTraces.Letter E) → Prop
  | none, none => True
  | some a, some b => b.src = π • a.src ∧ b.dst = π • a.dst ∧ b.mark = a.mark ∧
      b.made = a.made.map π.toEmbedding ∧ b.learnt = a.learnt.map π.toEmbedding ∧ b.label = π • a.label
  | _, _ => False

end SSA.PoolScripts
