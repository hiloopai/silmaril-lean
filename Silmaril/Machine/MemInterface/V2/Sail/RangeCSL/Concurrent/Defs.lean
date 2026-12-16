module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Thms
public import Silmaril.SSA.RangeCSL.Assertions.Thms
public import Silmaril.SSA.Krishnaswami.Conc.StepTot.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/-! # Guarded Sail bulk actions for Neel Krishnaswami's concurrent SSA -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

abbrev Resource := Silmaril.SSA.RangeCSL.Heap

inductive Base where
  | name | call | reply | resource

inductive Action where
  | choice | bulk

/-- A bulk instruction takes a resolved call and returns its Sail outcome.
Choice is the independent scheduler action required by the calculus. -/
abbrev sig : Sig where
  Base := Base
  POp := Empty
  psrc := Empty.elim
  ptrg := Empty.elim
  EOp := Action
  esrc := fun | .choice => .unit | .bulk => .base .call
  etrg := fun _ => .base .reply

scoped instance : Nominal Nat Bulk.Outcome := Nominal.discrete _ _
scoped instance : Nominal Nat Bulk.Call := Nominal.discrete _ _

def base (V : Type) : Base → Type
  | .name => Nat
  | .call => Bulk.Call
  | .reply => Bulk.Outcome
  | .resource => Resource V

@[reducible] instance nominal (V : Type) (b : Base) : Nominal Nat (base V b) :=
  match b with
  | .name => inferInstanceAs (Nominal Nat Nat)
  | .call => Nominal.discrete Nat Bulk.Call
  | .reply => Nominal.discrete Nat Bulk.Outcome
  | .resource => Nominal.discrete Nat (Resource V)

abbrev actions (V : Type) := actSigOf sig (base V)

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)

open Classical in
/-- Partial-resource semantics for the successful, fixed-policy fragment.
Ownership failure faults here even when a physical call could run. -/
noncomputable def step : (k : Action) → (actions V).Arg k → Resource V →
    Option (Set (Res Nat (Bulk.Outcome × Resource V)))
  | .choice, _, w => some {o | o = Res.mk ∅ (Bulk.Outcome.ok 0, w) ∨
                                o = Res.mk ∅ (Bulk.Outcome.ok 1, w)}
  | .bulk, c, w => if Bulk.Allowed policy c ∧ OwnsCall w c then
      some {Res.mk ∅ (Bulk.Outcome.ok (Bulk.Call.dst c), after fresh c w)} else none

noncomputable def machine : _root_.SSA.Machine Nat (actions V) (Resource V) :=
  ⟨fun a w => step fresh policy a.kind a.arg w⟩

noncomputable def scheduler : (machine fresh policy).Sched where
  ch := ⟨Action.choice, PUnit.unit⟩
  l := Bulk.Outcome.ok 0
  r := Bulk.Outcome.ok 1
  ne := by intro h; cases h
  fix_ch := fun _ => rfl
  fix_res := fun _ _ => rfl
  step_eq := fun _ => rfl

noncomputable def model : Ref.Model Nat sig (Resource V) where
  base := base V
  pop := fun f => nomatch f
  pop_smul := fun f => nomatch f
  mach := machine fresh policy
  sched := scheduler fresh policy
  loc := Base.name
  ofName := id
  ofName_smul := fun _ _ => rfl

/-- The ghost records the caller's initial shares and payloads. -/
def spec : Spec (model fresh policy) Action.bulk where
  G := .base Base.resource
  pre := fun (c : Bulk.Call) (h : Resource V) =>
    {w | Bulk.Allowed policy c ∧ OwnsCall h c ∧ w = h}
  post := fun (c : Bulk.Call) (h : Resource V) (r : Bulk.Outcome) =>
    {w | r = .ok c.dst ∧ w = after fresh c h}
  pre_smul := fun _ _ _ _ h => h
  post_smul := fun _ _ _ _ _ h => h

def names : NameTy (model fresh policy) Base.name :=
  ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

local instance : SepAlg (Tok Nat (Resource V)) :=
  (inferInstance : NomSepAlg Nat (Tok Nat (Resource V))).toSepAlg

/-- One possible thread interpretation. Formulas describe exact resources
at level zero. The operation rules allow any thread interpretation. -/
def threads : ThrModel (model fresh policy) where
  Fml := Resource V
  sem := fun h => {(h, emp)}
  sem_smul := fun π h _ hp => by
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact Prod.ext rfl (NomSepAlg.smul_emp π)
  lvl := fun _ => 0
  lvl_smul := fun _ _ => rfl
  tid := Base.name
  tidN := names fresh policy
  lck := Base.name
  lckN := names fresh policy

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent
