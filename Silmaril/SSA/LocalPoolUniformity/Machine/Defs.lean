module

public import Silmaril.SSA.LocalPoolUniformity.Ledger.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-! A local allocator in **Neel Krishnaswami**'s typed machine interface.
Allocation needs a counter. Only the argument can supply a predecessor name. -/

@[expose] public section

namespace SSA.LocalPoolUniformity

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

def invariant : StInv ℤ Store where
  carrier := {w | Admissible w}
  emp_mem := fun _ h => by cases h
  down := admissibleDown
  smul_mem := admissibleSmul

abbrev World := invariant.St
scoped instance worldAlg : SepAlg World := (inferInstance : NomSepAlg ℤ World).toSepAlg

/-- The owner has no checkpoint. -/
def owner (m : Ledger) (n : Reg) : World := ⟨(m, n, none), fun _ h => by cases h⟩

abbrev clock (i : ℕ) := owner emp (some ⟨i⟩)

/-- A cell, possibly still with the issuing thread's counter. -/
def ticket (k : ℤ) (u : Credit) (n : Reg) : World := owner (FMap.single k ⟨u⟩) n

abbrev issued (k : ℤ) (u : Credit) := ticket k u (some ⟨u.1 + 1⟩)

/-- The observer's only resource. -/
def checkAt (j : ℕ) : World :=
  ⟨(emp, none, some ⟨j⟩), fun _ _ => ⟨(fun _ h => by cases h), fun _ _ _ _ _ _ h => by cases h⟩⟩

inductive Op where
  | issue | wait | choose

/-- One name sort, no pure instructions, and the mandatory binary scheduler. -/
abbrev lang : Sig where
  Base := Unit
  POp := Empty
  EOp := Op
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc := fun | .issue => .sum .unit (.base ()) | _ => .unit
  etrg := fun | .issue => .base () | .wait => .zero | .choose => .sum .unit .unit

abbrev base (_ : lang.Base) := ℤ
abbrev realSig := Ref.actSigOf lang base
abbrev Arg := Unit ⊕ ℤ
abbrev ask (a : Arg) : realSig.Act := ⟨Op.issue, a⟩

/-- Either request may select a rank. Only a named request can link. -/
def allowed (a : Arg) : Rank ⊕ ℤ → Prop
  | .inl _ => True
  | .inr l => a = .inr l

/-- Replace exactly the counter, keeping an arbitrary residual part. -/
def Growth (k : ℤ) (u : Credit) (w w' : World) : Prop :=
  ∃ g, Join (clock u.1) g w ∧ Join (issued k u) g w'

def HasClock (w : World) : Prop := ∃ i g, Join (clock i) g w

/-- Restrict the fresh key simultaneously in the result and updated world. -/
def outcomes (a : Arg) (w : World) : Set (Res ℤ (ℤ × World)) :=
  {o | ∃ i k v w', allowed a v ∧ k ∉ supp a ∧ k ∉ supp w ∧
    Growth k (i, v) w w' ∧ o = Res.mk {k} (k, w')}

open Classical in
noncomputable def machine : Machine ℤ realSig World where
  step
    | ⟨Op.issue, a⟩, w => if HasClock w then some (outcomes a w) else none
    | ⟨Op.wait, _⟩, _ => some ∅
    | ⟨Op.choose, _⟩, w => some {o | o = Res.mk ∅ (Sum.inl (), w) ∨ o = Res.mk ∅ (Sum.inr (), w)}

noncomputable def scheduler : machine.Sched where
  ch := ⟨Op.choose, ()⟩
  l := Sum.inl ()
  r := Sum.inr ()
  ne := Sum.inl_ne_inr
  fix_ch _ := rfl
  fix_res _ b := by cases b <;> rfl
  step_eq _ := rfl

noncomputable abbrev model : Ref.Model ℤ lang World where
  base := base
  pop p := p.elim
  pop_smul p := p.elim
  mach := machine
  sched := scheduler
  loc := ()
  ofName := id
  ofName_smul _ _ := rfl

abbrev sig := ghostSig ℤ realSig (Ref.TyDen base) World

/-- In the restricted machine all ghost instructions fault. -/
def realOp (a : sig.Act) : Prop := ∃ f : Op, a.kind = .inl f

inductive Mode where
  | real | typed

/-- Compare both on exactly the same trees. The typed machine is the
one used in the original pool interpretation of label equality. -/
noncomputable def engine : Mode → Machine ℤ sig World
  | .real => model.M.only realOp
  | .typed => model.Mt

abbrev liftOp (a : realSig.Act) : sig.Act := ⟨.inl a.kind, a.arg⟩

end SSA.LocalPoolUniformity
