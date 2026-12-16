module

public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms

/-!
# Nonblocking along a specified finite path

Neel Krishnaswami's concurrent SSA model §5.8 and L3(a).
This extension records the environment moves in the pinned
`Machine.ARuns`. See `NOTICES/KrishnaswamiSSA` for attribution.
-/

@[expose] public section

universe u

namespace SSA.NonblockingPaths

open Nom SepAlg

variable {A W : Type u}

/-- Together with the starting state, the list of these records determines
all observer states and the labels of every move, including self-loops. -/
structure Move (E : Env A W) where
  made : Finset A
  marked : Bool
  target : E.Q

/-- All names made by the environment, excluding private thread names. -/
def names [DecidableEq A] {E : Env A W} (path : List (Move E)) : Finset A :=
  path.foldr (fun e N => e.made ∪ N) ∅

/-- The observer remembers the moves in chronological order. Its frame
is unchanged. From an empty history only legal paths can be recorded. -/
def history (E : Env A W) : Env A W where
  Q := E.Q × List (Move E)
  frame s := E.frame s.1
  move s N b t := E.move s.1 N b t.1 ∧ t.2 = s.2 ++ [⟨N, b, t.1⟩]

namespace Move

variable {E : Env A W} [MulAction (FinPerm A) E.Q]

def rename (π : FinPerm A) (e : Move E) : Move E :=
  ⟨e.made.map π.toEmbedding, e.marked, π • e.target⟩

theorem rename_one (e : Move E) : rename 1 e = e := by
  unfold rename
  rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul]

theorem rename_mul (π ρ : FinPerm A) (e : Move E) :
    rename (π * ρ) e = rename π (rename ρ e) := by
  simp only [rename, Finset.map_map, mul_smul]
  rfl

end Move

instance historyAction (E : Env A W) [MulAction (FinPerm A) E.Q] :
    MulAction (FinPerm A) (history E).Q where
  smul π s := (π • s.1, s.2.map (Move.rename π))
  one_smul s := by
    change ((1 : FinPerm A) • s.1, s.2.map (Move.rename 1)) = s
    simp only [one_smul, funext Move.rename_one, List.map_id']
    rfl
  mul_smul π ρ s := by
    change ((π * ρ) • s.1, s.2.map (Move.rename (π * ρ))) =
      (π • ρ • s.1, (s.2.map (Move.rename ρ)).map (Move.rename π))
    rw [mul_smul, List.map_map, funext (Move.rename_mul π ρ)]
    rfl

variable [DecidableEq A] [Infinite A] {S : ActSig.{u}} [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  (M : Machine A S W) {X : Type u} [Nominal A X]

/-- A finite run on the original machine, indexed by the exact ordered
list of environment moves. Only the move constructor extends the list. -/
inductive Runs (E : Env A W) :
    Finset A → Tree S.R X → W → E.Q → List (Move E) →
    Finset A → Finset A → Tree S.R X → W → E.Q → Prop
  | refl (D c h q) : Runs E D c h q [] ∅ ∅ c h q
  | step {D c c' c'' h h' h'' w w' q q'' path B B' N} :
      Join h (E.frame q) w → M.Step c w B c' w' → Join h' (E.frame q) w' → Disjoint B D →
      Runs E (D ∪ B) c' h' q path B' N c'' h'' q'' →
      Runs E D c h q path (B ∪ B') N c'' h'' q''
  | move {D c c' h h' w q q' q'' path B N N' b} :
      E.move q N b q' → Join h (E.frame q') w → Disjoint N D → Disjoint N (supp h) →
      Runs E (D ∪ N) c h q' path B N' c' h' q'' →
      Runs E D c h q (⟨N, b, q'⟩ :: path) B (N ∪ N') c' h' q''

/-- Completion on the specified path, with the same environment names.
The thread can choose different steps and make different private names. -/
def Ends (E : Env A W) (D : Finset A) (c : Tree S.R X) (h : W)
    (q : E.Q) (path : List (Move E)) (N : Finset A) (q' : E.Q) : Prop :=
  (∃ B x h', Runs M E D c h q path B N (Tree.ret x) h' q') ∨
    ∃ B c' h', Runs M E D c h q path B N c' h' q' ∧ M.ADiv E.still (D ∪ B ∪ N) c' h' q'

/-- Same tests as `Machine.NbAt`, with the path of the covering run
required of the run that exits or diverges. -/
def AlongPaths (D : Finset A) (c : Tree S.R X) (w : W) : Prop :=
  ∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (G : Finset A) (q q' : E.Q),
    D ∪ supp w ⊆ G → E.Named G → Supports (↑G : Set A) q → E.Fits w q →
    ∀ path B N c' h', Runs M E G c w q path B N c' h' q' → Ends M E G c w q path N q'

/-- The framed, fault-free segment predicate with exact finite paths. -/
def nonblocking : M.SegPred :=
  fun _ _ D c h => ∀ g w, Join h g w → ¬ M.Faults c w ∧ AlongPaths M D c w

end SSA.NonblockingPaths
