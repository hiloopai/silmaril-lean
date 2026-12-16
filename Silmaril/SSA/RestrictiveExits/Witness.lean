module

public import Silmaril.SSA.RestrictiveExits.Thms
public import Silmaril.SSA.Conservativity.Uniformity

/-!
# Two closed real regions in Neel Krishnaswami's pinned calculus

The state is either empty or one exclusive resource. A deterministic
read-only instruction always returns right. Its valid partial specification
also admits left and the loss of the resource. The only other instruction
is the scheduler. There are no region axioms.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity

abbrev State := PUnit.{1} ⊕ PUnit.{1}
abbrev free : State := .inl ()
abbrev full : State := .inr ()

scoped instance algebra : NomSepAlg ℕ State where
  Join x y z := (x = free ∧ y = z) ∨ (y = free ∧ x = z)
  emp := free
  join_comm h := h.symm
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩|⟨rfl, rfl⟩) h
    · exact ⟨abc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, .inl ⟨rfl, rfl⟩, h⟩
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_func := by grind
  join_cancel := by grind
  join_smul := by
    rintro π x y z (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

inductive Action where
  | read | schedule
  deriving DecidableEq

@[reducible] def sig : Sig where
  Base := Std.SBase
  POp := Empty
  EOp := Action
  psrc _ := .unit
  ptrg _ := .unit
  esrc _ := .unit
  etrg _ := .sum .unit .unit

@[reducible] def model : Model ℕ sig State where
  base := Conservativity.Uniformity.base
  pop f := f.elim
  pop_smul f _ := f.elim
  mach := ⟨fun a w => match a.kind with
    | .schedule => some {z | z = Res.mk ∅ (Sum.inl PUnit.unit,w) ∨ z = Res.mk ∅ (Sum.inr PUnit.unit,w)}
    | .read => some {Res.mk ∅ (Sum.inr PUnit.unit,w)}⟩
  sched :=
    { ch := ⟨.schedule, PUnit.unit⟩
      l := Sum.inl PUnit.unit
      r := Sum.inr PUnit.unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName _ := .unit
  ofName_smul _ _ := rfl

@[reducible] def threads (F : Type) [Nominal ℕ F] : ThrModel model where
  Fml := F
  sem _ := {(inferInstance : NomSepAlg ℕ (Part ℕ State F)).emp}
  sem_smul π _ _ h := by obtain rfl := h; exact NomSepAlg.smul_emp π
  lvl _ := 0
  lvl_smul _ _ := rfl
  tid := .tid
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := .lck
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def specs : Specs model where
  sp
    | .read =>
      { G := .unit, pre := fun _ _ => {full}, post := fun _ _ _ => Set.univ,
        pre_smul := fun _ _ _ _ h => by obtain rfl := h; rfl
        post_smul := fun _ _ _ _ _ _ => trivial }
    | .schedule =>
      { G := .unit, pre := fun _ _ => {free}, post := fun _ _ _ => {free},
        pre_smul := fun _ _ _ _ h => by obtain rfl := h; rfl
        post_smul := fun _ _ _ _ _ h => by obtain rfl := h; rfl }
  fresh _ := False
  ax _ _ _ _ := False

def noAx (T : ThrModel model) : CAx T := fun _ _ _ _ => False

abbrev ret : sig.LTy := .arr .unit

/-- Left loops forever. Right returns immediately. -/
def branch : Reg sig [.sum .unit .unit] ret :=
  .case (.var .z) (.app (.fix .stoup (.snd .stoup)) .unit) (.app .stoup .unit)

def direct : Reg sig [] ret := .op .read .unit branch

def bound : Reg sig [] ret := .op .read .unit (.slet .stoup branch)

def input (T : ThrModel model) : CAssn T [] :=
  liftA T ((specs.sp .read).preAt .unit .unit)

def tight (T : ThrModel model) : LTyR T.parts [] ret := .arr _ (input T).wk .one

def wide (T : ThrModel model) : LTyR T.parts [] ret := .arr _ .top .one

end Silmaril.SSA.RestrictiveExits.Witness
