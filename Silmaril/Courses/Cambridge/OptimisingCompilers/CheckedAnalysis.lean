module

public import Silmaril.Courses.Cambridge.OptimisingCompilers.AbstractInterpretation
public import Silmaril.Courses.Cambridge.OptimisingCompilers.PointsTo
public import Silmaril.SSA.Analysis.Thms

/-! # Checked forward analyses using the Cambridge course domains

The sign table and pointer-store semantics come from the course modules
above. These adapters use the shared prefix theorem on arbitrary graphs.
-/

@[expose] public section

namespace Silmaril.Courses.Cambridge.OptimisingCompilers.CheckedAnalysis

open Silmaril.SSA.Analysis AbstractInterpretation

variable {P : Type}

/-- Observe an integer at each point. The carrier, inclusion and
concretization are the course sign domain. -/
structure SignFact {S : P → Type} (read : (p : P) → S p → Int) (_ : P) where
  sign : Sign

variable {S : P → Type} {read : (p : P) → S p → Int}

instance : Domain S (SignFact read) where
  le _ a b := a.sign.le b.sign
  holds p a s := read p s ∈ a.sign.γ

instance (p : P) : DecidableRel (Domain.le (S := S) (A := SignFact read) p) :=
  fun a b => inferInstanceAs (Decidable (a.sign = b.sign ∨ b.sign = .top))

instance : OrderSound S (SignFact read) where
  weaken := by
    intro p a b s h hv
    change read p s ∈ b.sign.γ
    rcases h with h | h
    · rw [← h]; exact hv
    · rw [h]; exact Set.mem_univ _

variable (F : Flow P) (get : (p : P) → F.State p → Int)

/-- Transfer for an observation whose change along each edge has a known sign. -/
def addSigns (init : Sign) (delta : F.Edge → Sign) : Transfer F (SignFact get) where
  seed := ⟨init⟩
  next e a := ⟨a.sign.add (delta e)⟩

theorem addSigns_sound (init : Sign) (delta : F.Edge → Sign)
    (entry : ∀ s, F.entry s → get F.start s ∈ init.γ)
    (step : ∀ e s t, F.step e s t →
      get (F.dst e) t - get (F.src e) s ∈ (delta e).γ) :
    (addSigns F get init delta).Sound where
  seed h := entry _ h
  next e a {s t} hs st := by
    change get (F.dst e) t ∈ (a.sign.add (delta e)).γ
    have h := Sign.add_sound (show get (F.src e) s ∈ a.sign.γ from hs) (step e s t st)
    simpa using h

/-- An unbounded concrete loop with a stable abstract answer. -/
abbrev increment : Flow Unit where
  State _ := Int
  start := ()
  entry n := n = 1
  Edge := Unit
  src _ := ()
  dst _ := ()
  step _ n m := m = n + 1

def incrementEdges : Edges increment := ⟨[()], fun _ => List.mem_cons_self⟩

def incrementSigns := addSigns increment (fun _ n => n) .pos (fun _ => .pos)

theorem increment_positive {n : Int} (r : Reachable increment () n) : 0 < n := by
  have valid : incrementSigns.Sound := addSigns_sound _ _ _ _
    (by intro s h; change s = 1 at h; subst s; exact Int.zero_lt_one)
    (by intro e s t h; change t = s + 1 at h; change 0 < t - s; rw [h]; simp)
  have ok : check incrementEdges incrementSigns (fun _ => ⟨.pos⟩) = true := by decide
  exact reachable_sound (check_sound valid ok) r

open PointsTo

variable {V : Type} [DecidableEq V]

/-- Route the course's pointer instructions along a graph. Constraints can be
flow-insensitive even though reachability follows the graph. -/
def pointers {E : Type} (start : P) (src dst : E → P) (code : E → Stmt V) : Flow P where
  State _ := Store V
  start := start
  entry σ := σ = Store.init
  Edge := E
  src := src
  dst := dst
  step e σ τ := τ = Stmt.exec σ (code e)

variable {E : Type} {start : P} {src dst : E → P} {code : E → Stmt V}
variable {pt : AVal V → Set (AVal V)}

/-- Reuse statement preservation. Any solution covering the graph suffices. -/
theorem pointers_checked (sat : ∀ e, (code e).Sat pt) :
    Checked (pointers start src dst code) (fun _ σ => Inv pt σ) where
  entry h := by subst_vars; simp [PointsTo.Inv, Store.init]
  edge e {_ _} hs st := st.symm ▸ Stmt.exec_inv (sat e) hs

/-- A disjoint solution excludes a common non-null location. In particular,
use `andersen_mem` or `SteensgaardSol.sat` for a program containing every edge. -/
theorem separate_locations (sat : ∀ e, (code e).Sat pt) {p : P} {σ : Store V}
    (r : Reachable (pointers start src dst code) p σ) {x y : V}
    (sep : Disjoint (pt (.var x)) (pt (.var y))) {l : Loc V}
    (hx : σ.val (.var x) = some l) : σ.val (.var y) ≠ some l := by
  have inv := reachable_sound (pointers_checked sat) r
  exact fun hy => Set.disjoint_left.mp sep (inv _ _ hx) (inv _ _ hy)

end Silmaril.Courses.Cambridge.OptimisingCompilers.CheckedAnalysis
