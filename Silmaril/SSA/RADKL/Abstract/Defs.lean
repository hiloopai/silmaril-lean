module

public import Silmaril.SSA.RADKL.Thms

/-!
# DKL abstract closure for closed ground programs

Dvir, Kammar and Lahav, ESOP 2024 (full version), §§6.6 and 7.1.
We use the characterization in Lemma 7.4. See the
[guide](../../../../docs/projects/compilers/ssa-v2/comparisons/ra-dkl.md).
-/

@[expose] public section

namespace SSA.RADKL

variable {n : ℕ} {V X : Type}

abbrev Transition (n : ℕ) (V : Type) := Mem n V × Mem n V

/-- Trace data apart from the result, which all rewrites preserve. -/
structure Trace (n : ℕ) (V : Type) where
  first : View n
  steps : List (Transition n V)
  last : View n

/-- Trace conditions of §6.1, including bounds for each local message. -/
structure Trace.Valid (t : Trace n V) : Prop where
  mem : ∀ s ∈ t.steps, ValidMem s.1 ∧ ValidMem s.2 ∧ s.1 ⊆ s.2
  grows : t.steps.Pairwise (fun s u => s.2 ⊆ u.1)
  first : ∀ s ∈ t.steps, Down s.1 t.first
  last : ∃ s ∈ t.steps, Down s.2 t.last
  order : t.first ≤ t.last
  bound : ∀ s ∈ t.steps, ∀ m ∈ s.2, m ∉ s.1 →
    t.first ≤ m.view ∧ m.view ≤ t.last ∧ t.first m.loc < m.time

def diagonal (a : View n) (xs : List (Mem n V)) (w : View n) : Trace n V :=
  ⟨a, xs.map (fun μ => (μ, μ)), w⟩

/-- Does some transition actually add a message? -/
def Trace.Active (t : Trace n V) : Prop := ∃ s ∈ t.steps, ∃ m ∈ s.2, m ∉ s.1

/-- A site in the chronicle. The distinguished messages are factored out
of the output snapshot and of every later snapshot. -/
structure Site (n : ℕ) (V : Type) where
  first : View n
  pre : List (Transition n V)
  before : Mem n V
  rest : Mem n V
  post : List (Transition n V)
  last : View n

def Site.fresh (s : Site n V) (m : Msg n V) : Prop :=
  m ∉ s.rest ∧ ∀ u ∈ s.post, m ∉ u.1 ∧ m ∉ u.2

noncomputable def Site.fill (s : Site n V) (ms : List (Msg n V)) : Trace n V :=
  letI := Classical.decEq (Msg n V)
  let add := fun μ => ms.toFinset ∪ μ
  ⟨s.first, s.pre ++ (s.before, add s.rest) :: s.post.map (fun u => (add u.1, add u.2)), s.last⟩

/-- Pull both delimiter views and every message view. -/
noncomputable def Trace.pulled (t : Trace n V) (e : Msg n V) : Trace n V :=
  letI := Classical.decEq (Msg n V)
  let f := fun μ : Mem n V => μ.image (RADKL.pulled e)
  ⟨pull e t.first, t.steps.map (fun u => (f u.1, f u.2)), pull e t.last⟩

/-- The three abstract rules of Table 1. For Dilute, d can already be
present in the input history. Only e must be new. The unpulled intermediate
data on the left need not form a valid trace. -/
inductive AbstractStep : Trace n V → Trace n V → Prop
  | tighten (s : Site n V) (d e : Msg n V) (fd : s.fresh d) (fe : s.fresh e)
      (new : d ∉ s.before) (loc : d.loc = e.loc) (val : d.val = e.val)
      (start : d.start = e.start) (time : d.time = e.time) (le : d.view ≤ e.view) :
      AbstractStep (s.fill [d]) (s.fill [e])
  | absorb (s : Site n V) (d e : Msg n V) (fd : s.fresh d) (fe : s.fresh e)
      (fm : s.fresh {e with start := d.start}) (nd : d ∉ s.before) (ne : e ∉ s.before)
      (dov : Dovetail d e) :
      AbstractStep (s.fill [d, e]) (s.fill [{e with start := d.start}])
  | dilute (s : Site n V) (d e : Msg n V) (fd : s.fresh d) (fe : s.fresh e)
      (new : e ∉ s.before) (dov : Dovetail d e) (val : d.val = e.val) :
      AbstractStep ((s.fill [d]).pulled e) (s.fill [d, e])

/-- Retroactive presentation (Lemma 7.4). Close a concrete program
denotation under abstract steps, admitting only valid target traces. -/
inductive Abstract (p : Code n V X) : Trace n V → X → Prop
  | seed {a xs w r} (h : denote p a xs w r) : Abstract p (diagonal a xs w) r
  | step {s t r} (h : Abstract p s r) (rule : AbstractStep s t)
      (ok : t.Valid) : Abstract p t r

/-- Abstract inclusion on *all* chronicles, including local publications. -/
def Refines (p q : Code n V X) : Prop := ∀ t r, Abstract p t r → Abstract q t r

end SSA.RADKL
