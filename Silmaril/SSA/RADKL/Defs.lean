module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Relation

/-!
# The read-only fragment of Dvir, Kammar and Lahav's RA trace model

New formalization for Neel Krishnaswami's comparison in *ssa-v2* §9.5.
See [the guide](../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md)
for the correspondence with ESOP 2024 (full version), §§5–7.
-/

@[expose] public section

namespace SSA.RADKL

variable {n : ℕ} {V X : Type}

/-- One rational timestamp per fixed location. -/
abbrev View (n : ℕ) := Fin n → ℚ

/-- The occupied interval is open at `start` and closed at `view loc`. -/
structure Msg (n : ℕ) (V : Type) where
  loc : Fin n
  val : V
  start : ℚ
  view : View n

def Msg.time (m : Msg n V) : ℚ := m.view m.loc

abbrev Mem (n : ℕ) (V : Type) := Finset (Msg n V)

/-- At each location the view names a message and dominates its entire view. -/
def Down (μ : Mem n V) (a : View n) : Prop :=
  ∀ i, ∃ m ∈ μ, m.loc = i ∧ m.time = a i ∧ m.view ≤ a

/-- The points-to graph excludes self edges. -/
def Edge (μ : Mem n V) (d e : Msg n V) : Prop :=
  d ∈ μ ∧ e ∈ μ ∧ d ≠ e ∧ d.view e.loc = e.time

/-- Well-formed memories of §5.3. Nonemptiness and downward closure give
a message at every location. Only minimal messages may participate in cycles. -/
structure ValidMem (μ : Mem n V) : Prop where
  inhabited : μ.Nonempty
  segment : ∀ m ∈ μ, m.start < m.time
  apart : ∀ d ∈ μ, ∀ e ∈ μ, d.loc = e.loc → d ≠ e → d.time ≤ e.start ∨ e.time ≤ d.start
  causal : ∀ m ∈ μ, Down μ m.view
  minimal : ∀ m, Relation.TransGen (Edge μ) m m → ∀ d ∈ μ, d.loc = m.loc → m.time ≤ d.time

/-- First-order code with storable data V and result X. For finite V this is
a finite decision tree. Each read has an exhaustive, typed continuation. -/
inductive Code (n : ℕ) (V X : Type)
  | ret (x : X)
  | ask (i : Fin n) (k : V → Code n V X)

def Code.load (i : Fin n) : Code n V V := .ask i .ret

/-- Compose two decision trees, substituting for their return leaves. -/
def Code.bind {Y : Type} (p : Code n V X) (k : X → Code n V Y) : Code n V Y :=
  match p with
  | .ret x => k x
  | .ask i f => .ask i (fun v => (f v).bind k)

/-- Exact operational evaluation without spontaneous view forwarding. -/
inductive Eval (μ : Mem n V) : Code n V X → View n → View n → X → Prop
  | ret {r a} : Eval μ (.ret r) a a r
  | ask {i a k b r} (m : Msg n V) (hit : m ∈ μ) (key : m.loc = i) (can : a i ≤ m.time)
      (next : Eval μ (k m.val) (a ⊔ m.view) b r) : Eval μ (.ask i k) a b r

/-- A read-only transition is the identity on its snapshot. Growth between
snapshots represents interference. The witness for `last` forces nonemptiness. -/
structure Valid (a : View n) (xs : List (Mem n V)) (w : View n) : Prop where
  mem : ∀ μ ∈ xs, ValidMem μ
  grows : xs.Pairwise (· ⊆ ·)
  first : ∀ μ ∈ xs, Down μ a
  last : ∃ μ ∈ xs, Down μ w
  order : a ≤ w

/-- Monotone dovetailing. -/
def Dovetail (d e : Msg n V) : Prop :=
  d.loc = e.loc ∧ d.time = e.start ∧ d.view ≤ e.view ∧ d.start < d.time ∧ e.start < e.time

/-- Pull the boundary timestamp of a condensed segment to its right endpoint. -/
def pull (e : Msg n V) (a : View n) : View n :=
  fun i => if i = e.loc ∧ a i = e.start then e.time else a i

def pulled (e m : Msg n V) : Msg n V := { m with view := pull e m.view }

/-- Replace an environment message everywhere it appears. -/
noncomputable def replace (e : Msg n V) (new : List (Msg n V)) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  if e ∈ μ then new.toFinset ∪ μ.erase e else μ

/-- Pull throughout the chronicle, even before the removed message appears. -/
noncomputable def condense (e : Msg n V) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  (μ.erase e).image (pulled e)

/-- Generating and concrete rules of Table 1, restricted to read-only
transitions. The abstract layer in `Abstract.Defs` can add local messages. -/
inductive Rewrite : View n → List (Mem n V) → View n →
    View n → List (Mem n V) → View n → Prop
  | stutter {a xs ys w μ} : Rewrite a (xs ++ ys) w a (xs ++ μ :: ys) w
  | mumble {a xs μ ys w} : Rewrite a (xs ++ μ :: μ :: ys) w a (xs ++ μ :: ys) w
  | rewind {b a xs w} (le : b ≤ a) : Rewrite a xs w b xs w
  | forward {w z a xs} (le : w ≤ z) : Rewrite a xs w a xs z
  | loosen {a xs w} (e d : Msg n V) (key : d.loc = e.loc) (value : d.val = e.val)
      (left : d.start = e.start) (right : d.time = e.time) (le : d.view ≤ e.view) :
      Rewrite a xs w a (xs.map (replace e [d])) w
  | expel {a xs w} (d e : Msg n V) (h : Dovetail d e) :
      Rewrite a xs w a (xs.map (replace {e with start := d.start} [d, e])) w
  | condense {xs a w} (d e : Msg n V) (h : Dovetail d e) (value : d.val = e.val)
      (present : ∀ μ ∈ xs, e ∈ μ → d ∈ μ) :
      Rewrite a xs w (pull e a) (xs.map (RADKL.condense e)) (pull e w)

abbrev Beh (n : ℕ) (V X : Type) := View n → List (Mem n V) → View n → X → Prop

/-- Least closure, retaining only traces and preserving the result. -/
inductive Close (P : Beh n V X) : Beh n V X
  | seed {a xs w r} (valid : Valid a xs w) (h : P a xs w r) : Close P a xs w r
  | step {a xs w r b ys z} (h : Close P a xs w r) (rule : Rewrite a xs w b ys z)
      (valid : Valid b ys z) : Close P b ys z r

/-- The primitive read seed uses *equal* delimiter views and points at a message. -/
def read (i : Fin n) : Beh n V V :=
  Close fun a xs w r => ∃ μ m, xs = [μ] ∧ m ∈ μ ∧ m.loc = i ∧
    m.time = a i ∧ a = w ∧ m.val = r

/-- Closed trace bind of §6.3 with possibly different intermediate views. -/
def seq {Y : Type} (P : Beh n V X) (K : X → Beh n V Y) : Beh n V Y :=
  Close fun a xs w r =>
    ∃ ys zs b c v, xs = ys ++ zs ∧ P a ys b v ∧ b ≤ c ∧ K v c zs w r

/-- Closed return and closed bind of a primitive read with its continuation. -/
def denote : Code n V X → Beh n V X
  | .ret x => Close fun a xs w r => ∃ μ, xs = [μ] ∧ a = w ∧ r = x
  | .ask i k => seq (read i) fun v => denote (k v)

/-- Concrete trace inclusion. The implementation comes first. -/
def Included (p q : Code n V X) : Prop :=
  ∀ a xs w r, denote p a xs w r → denote q a xs w r

end SSA.RADKL
