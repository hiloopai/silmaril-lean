module

public import Silmaril.SSA.RestrictiveExits.Counterexample

/-! A loop-free test of Neel Krishnaswami's threaded S8. The read
always returns right. Its specification permits either result and loss
of the footprint. See NOTICES/KrishnaswamiSSA for the upstream pin. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity

open scoped Witness
open Witness (Action sig)

/-- Two copies of any given atom form the same maximal state. -/
inductive State
  | empty
  | atom (key : Set ℕ)
  | peak

scoped instance trivialAction : Nominal ℕ State where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  exists_supports _ := ⟨∅, fun _ _ => rfl⟩

def combine (x y z : State) : Prop :=
  (x = .empty ∧ y = z) ∨ (y = .empty ∧ x = z) ∨
    (∃ a, x = .atom a ∧ y = .atom a ∧ z = .peak)

open Classical in
scoped instance algebra : NomSepAlg ℕ State where
  Join := combine
  emp := .empty
  join_comm := by unfold combine; grind
  join_assoc := by
    intro a b c ab abc h k
    refine ⟨if a = .empty then abc else if b = .empty then c else b, ?_⟩
    grind [combine]
  join_emp _ := .inr (.inl ⟨rfl, rfl⟩)
  join_func := by unfold combine; grind
  join_cancel := by unfold combine; grind
  join_smul := fun _ _ _ _ h => h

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

abbrev outer := threads Witness.Distinct

def specs : Specs model where
  sp
    | .read =>
      { G := .unit, pre := fun _ _ => Set.range State.atom, post := fun _ _ _ => Set.univ,
        pre_smul := fun _ _ _ _ h => h
        post_smul := fun _ _ _ _ _ _ => trivial }
    | .schedule =>
      { G := .unit, pre := fun _ _ => {State.empty}, post := fun _ _ _ => {State.empty},
        pre_smul := fun _ _ _ _ h => h
        post_smul := fun _ _ _ _ _ h => h }
  fresh _ := False
  ax _ _ _ _ := False

def noAx (T : ThrModel model) : CAx T := fun _ _ _ _ => False

abbrev ret : sig.LTy := .arr (.sum .unit .unit)

/-- Pass the actual result to the caller. -/
def jump : Reg sig [.sum .unit .unit] ret := .app .stoup (.var .z)

def direct : Reg sig [] ret := .op .read .unit jump

def bound : Reg sig [] ret := .op .read .unit (.slet .stoup jump)

def input (T : ThrModel model) : CAssn T [] :=
  liftA T ((specs.sp .read).preAt .unit .unit)

def tight (T : ThrModel model) : LTyR T.parts [] ret := .arr _ (input T).wk .one

def wide (T : ThrModel model) : LTyR T.parts [] ret := .arr _ .top .one

/-- Grade of the single closed read, before executing the continuation. -/
abbrev readGrade {T : ThrModel model} (E : CEffAlg T) : E.E [] := E.act .read .unit

/-- Closed labels for the same example, with an unused unit argument. -/
def block (r : Reg sig [] ret) : Lbl sig [] ret (.arr .unit) := .lam r.wk

def entry (T : ThrModel model) (φ : Fx) : LTyR T.parts [] (.arr .unit) :=
  .arr _ (input T).wk φ

end Silmaril.SSA.RestrictiveExits.Total
