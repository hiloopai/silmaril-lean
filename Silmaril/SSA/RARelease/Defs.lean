module

public import Silmaril.SSA.RADKL.Abstract.Thms

/-!
# Observing release writes in Neel Krishnaswami's RA model

New comparison for *ssa-v2* §9.5, built on the read-only correspondence
with Dvir, Kammar and Lahav. See [the guide](../../../docs/ssa/ssa-v2/comparisons/ra-release.md).
-/

@[expose] public section

namespace SSA.RARelease

open Nom RADKL

variable {n : ℕ} {V X : Type}

/-- Leave a vacant natural-number slot immediately after each occupied endpoint. -/
def spaced (μ : Mem n V) : Tick n := fun i t => 2 * rank μ i t

/-- A first-order decision tree chooses a finite list of releases and a result. -/
structure Plan (n : ℕ) (V X : Type) where
  writes : List (Fin n × V)
  result : X

abbrev Program (n : ℕ) (V X : Type) := Code n V (Plan n V X)

/-- The private control data has discrete name action. Actual machine
payloads and final results use their given nominal actions. -/
instance : Nominal ℕ (Plan n V X) := Nominal.discrete _ _

/-- The releases have unit replies. Their arguments have already been computed. -/
noncomputable def emit (r : X) : List (Fin n × V) → Tree (raSig ℕ V).R X
  | [] => Tree.ret r
  | (i, v) :: rest => Silmaril.SSA.RAMovingFrame.storeThen n i.val v (emit r rest)

noncomputable def finish (p : Plan n V X) : Tree (raSig ℕ V).R X := emit p.result p.writes

noncomputable def compile (p : Program n V X) : Tree (raSig ℕ V).R X :=
  Tree.bind (lower p) finish

/-- The information about a release retained in the exact store. -/
structure Event (n : ℕ) (V : Type) where
  loc : Fin n
  value : V
  view : RA.View ℕ

def Event.op (e : Event n V) : Fin n × V := (e.loc, e.value)

def Event.time (e : Event n V) : ℕ := e.view.ts e.loc.val

variable [Nominal ℕ V]

/-- The event is present at its own timestamp. -/
def Has (h : RA.WStore ℕ V) (e : Event n V) : Prop :=
  ∃ H, h.val.val e.loc.val = some (.hist H) ∧ H.msg e.time = some (e.value, e.view)

/-- A write inserts at any vacant slot strictly above the writer's coordinate.
Only that coordinate changes, and the entire new view is published. -/
def Adds (h : RA.WStore ℕ V) (e : Event n V) (l : RA.WStore ℕ V) : Prop :=
  ∃ U H, h.val.val n = some (.view U) ∧ h.val.val e.loc.val = some (.hist H) ∧
    U.ts e.loc.val < e.time ∧ H.msg e.time = none ∧ e.view = U.set e.loc.val e.time ∧
    l.val = (h.val.put e.loc.val (some (.hist (H.add e.time (e.value, e.view))))).put n
      (some (.view e.view))

/-- Finite sequence of publications on actual well-formed pinned stores. -/
inductive Batch : RA.WStore ℕ V → List (Event n V) → RA.WStore ℕ V → Prop
  | nil {h} : Batch h [] h
  | cons {h e k es l} (head : Adds h e k) (tail : Batch k es l) : Batch h (e :: es) l

/-- Exact observable result of a read prefix followed by its chosen batch. -/
def Output (p : Program n V X) (c : Tick n) (μ : Mem n V) (a : View n)
    (h : RA.WStore ℕ V) (r : X) (l : RA.WStore ℕ V) : Prop :=
  ∃ b es k, Eval μ p a b ⟨es.map Event.op, r⟩ ∧ Represents c μ b k ∧
    Unchanged n h k ∧ Batch k es l

/-- The first release overwrites just one coordinate. An earlier view
there can issue the same release. With no writes all coordinates count. -/
def Fits (ws : List (Fin n × V)) (d b : View n) : Prop :=
  match ws with
  | [] => d = b
  | (i, _) :: _ => d i ≤ b i ∧ ∀ j, j ≠ i → d j = b j

end SSA.RARelease
