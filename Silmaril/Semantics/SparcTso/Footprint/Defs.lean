module

public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# SPARC TSO: buffered states and footprints of actions

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, "Buffered States" and the first half
of "Footprints": buffered states `Σ`, the identification `≈` of buffer entries,
consistency `⇑`, update `[σ|τ]`, TSO footprints `⟦λ⟧` of actions, sequential
composition `◁` of footsteps and footprints, the environment footprints `⟦L⟧*`
of lists of global writes, the empty-buffer predicate `ζ` and the parallel
composition `∥` of footprints (Prop. 3.8).

Representation choices, each checked against the v4 TeX:

* **Buffer entries.** The paper's `(V × ℕ)/≈`, with `(v,n) ≈ (v',m)` iff `n = m`
  and (`v = v'` or `n = 0`), is represented by its canonical forms `BEntry`:
  a single class `zero` for every `v₀` and `succ v n` for `v_{n+1}`.
  `BEntry.mk v n` is the class of `(v, n)` and `Thms.lean` proves
  `BEntry.quotientEquiv : Quotient BEntry.setoid ≃ BEntry Val`.
* **Locations.** `Locs = BLoc ∪ Loc` is `Locs Loc` with `glob x` for `x` and
  `buf x` for `x̄`, so `BLoc` is in bijection with and disjoint from `Loc`.
* **States.** The paper identifies `Σ` with its inclusion in
  `Locs ⇀_fin ((V×ℕ)/≈ ∪ V)`; a `BState` is that partial function, typed per
  location (`Cell`). Finiteness of the domain is the predicate `BState.Finite`
  rather than part of the type: every footprint below is proved to consist of
  finite states (`Thms.lean`), so the sets are subsets of the paper's `Σ × Σ`.
* **Union.** `σ₁ ∪ σ₂` is defined for all states and is left-biased; it is the
  paper's union of graphs whenever `σ₁ ⇑ σ₂`, which is exactly when the paper
  uses it. Every use in `◁` is under a consistency proved in `Thms.lean`.
* **Environment lists.** `Ls = lists(A_w)` is `List (Loc × Val)`, the pair
  `(x, v)` standing for `x := v`.
* **Parallel footprints.** `parFp` is the operator of Prop. 3.8 and requires both
  `σ₁ ⇑ σ₂` and `τ₁ ⇑ τ₂`, so that `τ₁ ∪ τ₂` is a state.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

/-- Classes `v_n` of `(V × ℕ)/≈`: `zero` is the single class of all `v₀`, and
`succ v n` is `v_{n+1}`. -/
inductive BEntry (Val : Type w) where
  | zero
  | succ (v : Val) (n : ℕ)
  deriving DecidableEq

namespace BEntry

variable {Val : Type w}

/-- The class `v_n` of `(v, n)`. -/
def mk (v : Val) : ℕ → BEntry Val
  | 0 => zero
  | n + 1 => succ v n

/-- The multiplicity `n` of `v_n`: the number of buffered writes (`σ[x̄]`). -/
def count : BEntry Val → ℕ
  | zero => 0
  | succ _ n => n + 1

/-- The paper's identification `(v, n) ≈ (v', m)` iff `n = m` and (`v = v'` or `n = 0`). -/
def Rel (p q : Val × ℕ) : Prop := p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0)

end BEntry

/-- All locations `Locs = BLoc ∪ Loc`: `glob x` is `x`, `buf x` is `x̄`. -/
inductive Locs (Loc : Type v) where
  | glob (x : Loc)
  | buf (x : Loc)
  deriving DecidableEq

/-- The values a location holds: `V` for `x`, `(V × ℕ)/≈` for `x̄`. -/
abbrev Cell {Loc : Type v} (Val : Type w) : Locs Loc → Type w
  | .glob _ => Val
  | .buf _ => BEntry Val

/-- Buffered states: partial functions on `Locs`, typed per location. The paper's
`Σ` consists of those with finite domain (`BState.Finite`). -/
abbrev BState (Loc : Type v) (Val : Type w) := (l : Locs Loc) → Option (Cell Val l)

namespace BState

variable {Loc : Type v} {Val : Type w}

/-- The empty state `[ ]`. -/
def empty : BState Loc Val := fun _ => none

/-- `dom(σ)`. -/
def dom (σ : BState Loc Val) : Set (Locs Loc) := {l | (σ l).isSome}

/-- `σ` has a finite domain, i.e. lies in the paper's `Σ`. -/
def Finite (σ : BState Loc Val) : Prop := σ.dom.Finite

/-- Consistency `σ₁ ⇑ σ₂`: the states agree on their common domain. -/
def Compat (σ₁ σ₂ : BState Loc Val) : Prop :=
  ∀ l a b, σ₁ l = some a → σ₂ l = some b → a = b

/-- Union of graphs, left-biased; the paper's `σ₁ ∪ σ₂` when `σ₁ ⇑ σ₂`. -/
def union (σ₁ σ₂ : BState Loc Val) : BState Loc Val := fun l => (σ₁ l).or (σ₂ l)

/-- `σ \ dom(τ) = σ↾(dom σ \ dom τ)`. -/
def sdiff (σ τ : BState Loc Val) : BState Loc Val :=
  fun l => if (τ l).isSome then none else σ l

/-- Update `[σ|τ] = (σ \ dom τ) ∪ τ`. -/
def upd (σ τ : BState Loc Val) : BState Loc Val := union (sdiff σ τ) τ

/-- `ζ(σ)`: every buffer location in `dom σ` holds `v₀` (`σ` has an empty buffer). -/
def Zeta (σ : BState Loc Val) : Prop := ∀ x e, σ (.buf x) = some e → e = .zero

/-- The global singleton `[x : v]`. -/
def gl [DecidableEq Loc] (x : Loc) (v : Val) : BState Loc Val
  | .glob y => if y = x then some v else none
  | .buf _ => none

/-- The buffer singleton `[x̄ : e]`. -/
def bf [DecidableEq Loc] (x : Loc) (e : BEntry Val) : BState Loc Val
  | .glob _ => none
  | .buf y => if y = x then some e else none

end BState

/-- Footsteps `(σ, τ) ∈ Σ × Σ`: required state and effect. -/
abbrev Footstep (Loc : Type v) (Val : Type w) := BState Loc Val × BState Loc Val

namespace Footstep

open BState

variable {Loc : Type v} {Val : Type w}

/-- The side condition of `(σ₁,τ₁) ◁ (σ₂,τ₂)`: `[σ₁|τ₁] ⇑ σ₂`. -/
def SeqOk (s₁ s₂ : Footstep Loc Val) : Prop := Compat (upd s₁.1 s₁.2) s₂.1

/-- `(σ₁,τ₁) ◁ (σ₂,τ₂) = (σ₁ ∪ (σ₂ \ dom τ₁), [τ₁|τ₂])`. -/
def seq (s₁ s₂ : Footstep Loc Val) : Footstep Loc Val :=
  (union s₁.1 (sdiff s₂.1 s₁.2), upd s₁.2 s₂.2)

/-- Both states have finite domains. -/
def Finite (s : Footstep Loc Val) : Prop := s.1.Finite ∧ s.2.Finite

end Footstep

open BState Footstep

variable {Loc : Type v} {Val : Type w}

/-- The unit footprint `{([ ], [ ])}`, which is `⟦[ ]⟧*` and `⟦δ⟧`. -/
def unitFp : Set (Footstep Loc Val) := {(empty, empty)}

/-- `S₁ ◁ S₂ = {s₁ ◁ s₂ | sᵢ ∈ Sᵢ, [σ₁|τ₁] ⇑ σ₂}`. -/
def seqFp (S₁ S₂ : Set (Footstep Loc Val)) : Set (Footstep Loc Val) :=
  {s | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, SeqOk s₁ s₂ ∧ s = s₁.seq s₂}

/-- Prop. 3.8: `S₁ ∥ S₂ = {(σ₁ ∪ σ₂, τ₁ ∪ τ₂) | (σᵢ,τᵢ) ∈ Sᵢ, ζ(σᵢ), ζ(τᵢ), σ₁ ⇑ σ₂, τ₁ ⇑ τ₂}`. -/
def parFp (S₁ S₂ : Set (Footstep Loc Val)) : Set (Footstep Loc Val) :=
  {s | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, Zeta s₁.1 ∧ Zeta s₁.2 ∧ Zeta s₂.1 ∧ Zeta s₂.2 ∧
    Compat s₁.1 s₂.1 ∧ Compat s₁.2 s₂.2 ∧ s = (union s₁.1 s₂.1, union s₁.2 s₂.2)}

/-- Every footstep of `S` has finite states: `S ⊆ Σ × Σ`. -/
def FiniteFp (S : Set (Footstep Loc Val)) : Prop := ∀ s ∈ S, s.Finite

variable [DecidableEq Loc]

/-- TSO footprints of actions (§3.4, Def. "TSO footprints"):
* `⟦x=v⟧ = {([x:v, x̄:v₀], [ ]), ([x̄:v_{n+1}], [ ]) | n ∈ ℕ}`
* `⟦x̄:=v⟧ = {([x̄:v'_n], [x̄:v_{n+1}]) | v' ∈ V, n ∈ ℕ}`
* `⟦x:=v⟧ = {([x:v', x̄:v''_{n+1}], [x:v, x̄:v''_n]) | v', v'' ∈ V, n ∈ ℕ}`
* `⟦δ⟧ = {([ ], [ ])}` -/
def Act.footprint : Act Loc Val → Set (Footstep Loc Val)
  | .read x v => {s | s = (union (gl x v) (bf x (.mk v 0)), empty) ∨
      ∃ n : ℕ, s = (bf x (.mk v (n + 1)), empty)}
  | .bufWrite x v => {s | ∃ (v' : Val) (n : ℕ), s = (bf x (.mk v' n), bf x (.mk v (n + 1)))}
  | .write x v => {s | ∃ (v' v'' : Val) (n : ℕ),
      s = (union (gl x v') (bf x (.mk v'' (n + 1))), union (gl x v) (bf x (.mk v'' n)))}
  | .skip => unitFp

/-- The footprint `{([x:v'], [x:v]) | v' ∈ V}` of a foreign global write `x := v`. -/
def envStep (x : Loc) (v : Val) : Set (Footstep Loc Val) :=
  {s | ∃ v' : Val, s = (gl x v', gl x v)}

/-- `⟦L⟧*` for `L ∈ Ls`: `⟦[ ]⟧* = {([ ],[ ])}` and
`⟦{x:=v};L⟧* = {([x:v'],[x:v]) | v' ∈ V} ◁ ⟦L⟧*`. -/
def envFp : List (Loc × Val) → Set (Footstep Loc Val)
  | [] => unitFp
  | (x, v) :: L => seqFp (envStep x v) (envFp L)

/-- The most recent write to `x` in `L`, if any (the global part of `β_L`). -/
def lastWrite : List (Loc × Val) → Loc → Option Val
  | [], _ => none
  | (y, w) :: L, x => (lastWrite L x).or (if y = x then some w else none)

/-! ## The worked example of §3.4 (location `x = ()`, values in `ℕ`) -/

namespace Example34

/-- `x̄:=2 ◁ x:=2 ◁ ⟦x:=3⟧* ◁ x=3`. -/
def C₁ : Set (Footstep Unit ℕ) :=
  seqFp (seqFp (seqFp (Act.bufWrite () 2).footprint (Act.write () 2).footprint)
    (envFp [((), 3)])) (Act.read () 3).footprint

/-- `x̄:=3 ◁ ⟦x:=2⟧* ◁ x=3 ◁ x:=3`. -/
def C₂ : Set (Footstep Unit ℕ) :=
  seqFp (seqFp (seqFp (Act.bufWrite () 3).footprint (envFp [((), 2)]))
    (Act.read () 3).footprint) (Act.write () 3).footprint

end Example34

end Silmaril.Semantics.SparcTso
