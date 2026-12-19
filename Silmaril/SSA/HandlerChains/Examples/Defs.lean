module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.RecordBasis.Example.Defs

/-! # Two uses of the unrooted singleton inputs

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

@[expose] public noncomputable section

namespace SSA.HandlerChains.Cells
open SSA.Std Ref BaseStructure SepAlg RecordDerivations
open RecordBasis.Example (Loc)
local notation "inputCell" => SSA.RecordBasis.Example.cell
local notation "I" => model ℕ

abbrev Stop : sig.LTy := .arr .unit
abbrev Out : LTyR I [] Stop := .arr .unit .top .one
abbrev In := Assn I [Loc]
abbrev Stages := Chain ℕ [] Stop Loc [Loc, .unit]

/-- Same unrooted predicate at every sort. -/
def color {Γ : Ctx sig} (n : ℕ) : Assn I Γ where
  sat _ := {w | ∃ a : ℕ, w = Heap.single a (.num n)}
  smul_mem π _ _ e := by obtain ⟨a, rfl⟩ := e; exact ⟨π • a, Heap.smul_single ..⟩

def colors {Γ : Ctx sig} (n : ℕ) : Assn I Γ := ((color 0).or (color 1)).or (color n)

def relay : RTm I [Loc] (.arr Loc) .reg := .app .stoup (.var .z)
def leave {Γ : Ctx sig} : RTm I Γ Stop .reg := .app .stoup .unit

/-- Acquire a cell at the incoming address before forgetting it. A
caller already owning that address can block the acquisition. -/
def offered : Assn I [.unit, Loc] where
  sat δ := {Heap.single δ.1.2 (.num 8)}
  smul_mem π _ _ e := by obtain rfl := e; exact Heap.smul_single ..

def put : RTm I [Loc] Stop .reg := .inhale .unit offered leave

def guard {Γ : Ctx sig} {l : sig.LTy} (B : Assn I Γ) (r : RTm I Γ l .reg) :=
  RTm.observe .unit B.wk r.wk

/-- The left label checks the input cell in its second stage. -/
def left : Stages := (relay, guard (colors 2) put, leave)

/-- The right label checks a retained cell after the acquisition. -/
def right : Stages := (.let_ .unit relay.wk, put, guard ((colors 3).star .top) leave)

/-- A middle label from one of the two premise proofs. -/
def middle (i : ℕ) : Stages := (guard (inputCell i) relay, put, leave)
def plain : Stages := (relay, put, leave)

/-- The name of the forgotten argument is now a key in the heap.
The assertion quantifies over that key, without choosing a name. -/
def deposited (P : In) : Assn I [.unit] where
  sat δ := {w | ∃ (a : ℕ) (t : Heap ℕ), t ∈ P.sat (δ.1, a) ∧ Join t (Heap.single a (.num 8)) w}
  smul_mem π δ _ h := by
    obtain ⟨a, t, ht, j⟩ := h
    refine ⟨π.toPerm a, π • t, P.smul_mem π (δ.1, a) t ht, ?_⟩
    simpa only [Heap.smul_single, Val.smul_num] using NomSepAlg.join_smul π j

def interface (i n : ℕ) : In := (inputCell i).or (inputCell n)

abbrev Proof (i : ℕ) (p q : Stages) :=
  Outer StageRule (.eqLab Out (label p) (label q) (port (inputCell i)))

abbrev both := (inputCell 0).or (inputCell 1)

/-- The constructed middle label has no initial color check. -/
abbrev mixed := cross left right

end SSA.HandlerChains.Cells

namespace SSA.HandlerChains.Limit
open Ref SSA.Std SepAlg Nom RecordDerivations
open RecordBasis.Example (Loc)
open Cells (Stop Out In leave both)
local notation "I" => model ℕ
abbrev Bit : sig.Ty := .sum .unit .unit

/-- Jump with the supplied tag, then ignore it and return unit. -/
def tag : Tm sig .pure [Loc] Bit → Chain ℕ [] Stop Loc [Bit] :=
  fun v => (.app .stoup v, leave)

def one := tag (.inl .unit)
def two := tag (.inr .unit)

end SSA.HandlerChains.Limit
