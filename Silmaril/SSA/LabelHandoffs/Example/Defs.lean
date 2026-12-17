module

public import Silmaril.SSA.LabelHandoffs.Thms
public import Silmaril.SSA.RecordBasis.Example.Thms

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Example
open Ref SSA.Std
open RecordBasis.Example (Loc)

abbrev I := model ℕ
abbrev Stop : sig.LTy := .arr .unit
abbrev Next : sig.LTy := .arr Loc

variable {Γ : Ctx sig}

abbrev exits : LTyR I Γ Stop := .arr .unit .top .one
abbrev domain (P : Assn I (Loc :: Γ)) := LTyR.arr Loc P Fx.none

/-- Allocate a cell containing 2. Pass the original address to the handler. -/
def send (Γ : Ctx sig) : RTm I (Loc :: Γ) Next .reg :=
  .op .alloc (numT 2) (.app .stoup (.var (.s .z)))

/-- The handler only observes that some part satisfies the predicate. -/
def look (P : Assn I Γ) : RTm I Γ Stop .reg :=
  .observe .unit P.wk (.app .stoup .unit)

/-- The label installed at the cut can use the witness in its ghost predicate. -/
def checked (P : Assn I (Loc :: Γ)) : RTm I Γ Stop (.lab Next) :=
  .slet (.lam (look P)) (.lam (send Γ))

/-- This label retains the new cell, drops the argument and has no ghost check. -/
def bare (Γ : Ctx sig) : RTm I Γ Stop (.lab Next) :=
  .lam (.op .alloc (numT 2) (.app .stoup .unit))

abbrev either := (RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)

/-- The witness is the key of the owned cell. The address argument
can differ from this key. -/
def selected : Assn I [Loc, Loc] where
  sat δ := {w | w ∈ either.sat (δ.1.1, δ.2) ∧ (δ.1.2 : ℕ) ∈ w.dom}
  smul_mem π δ w h :=
    ⟨either.smul_mem π (δ.1.1, δ.2) w h.1, Heap.smul_dom π w ▸ Finset.mem_map.mpr ⟨_, h.2, rfl⟩⟩

end SSA.LabelHandoffs.Example
