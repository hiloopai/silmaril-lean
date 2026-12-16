module

public import Silmaril.SSA.Conservativity.Choice
public import Silmaril.SSA.Krishnaswami.Lab.Fix.Thms

/-!
# A dead recursive component in Neel Krishnaswami's pinned λ_lab

We use the scheduler as the only action. The state and location value
are singletons. Thread and lock names remain natural numbers. The
auxiliary interpretation used to separate two derivations is internal.
-/

@[expose] public section
namespace SSA.Conservativity.Uniformity

open Ref Nom SepAlg
open scoped ProdAlg
open Choice (sig)

/-- A singleton nominal separation algebra. -/
scoped instance state : NomSepAlg ℕ PUnit.{1} where
  Join _ _ _ := True
  emp := .unit
  join_comm _ := trivial
  join_assoc _ _ := ⟨.unit, trivial, trivial⟩
  join_emp _ := trivial
  join_func _ _ := Subsingleton.elim _ _
  join_cancel _ _ := Subsingleton.elim _ _
  join_smul _ _ _ _ _ := trivial

/-- Thread and lock identifiers remain genuine names. -/
@[reducible] def base : Std.SBase → Type
  | .loc | .val => PUnit
  | .tid | .lck => ℕ

@[reducible] scoped instance baseNom (b : Std.SBase) : Nominal ℕ (base b) :=
  match b with
  | .loc | .val => inferInstanceAs (Nominal ℕ PUnit)
  | .tid | .lck => inferInstanceAs (Nominal ℕ ℕ)

/-- The only machine step chooses left or right and leaves the state alone. -/
@[reducible] noncomputable def model : Model ℕ sig PUnit where
  base := base
  pop _ _ := Sum.inl PUnit.unit
  pop_smul _ _ _ := rfl
  mach := ⟨fun _ w => some {z | z = Res.mk ∅ (Sum.inl PUnit.unit,w) ∨
    z = Res.mk ∅ (Sum.inr PUnit.unit,w)}⟩
  sched :=
    { ch := ⟨(), PUnit.unit⟩
      l := Sum.inl PUnit.unit
      r := Sum.inr PUnit.unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName _ := .unit
  ofName_smul _ _ := rfl

/-- A single closed formula denotes the empty part. -/
@[reducible] noncomputable def threads : ThrModel model where
  Fml := PUnit
  sem _ := {(inferInstance : NomSepAlg ℕ (Part ℕ PUnit PUnit)).emp}
  sem_smul π _ _ h := by obtain rfl := h; exact NomSepAlg.smul_emp π
  lvl _ := 0
  lvl_smul _ _ := rfl
  tid := .tid
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := .lck
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The trivial scheduler triple with no freshness promise or region axiom. -/
def specs : Specs model where
  sp _ :=
    { G := .unit
      pre _ _ := {emp}
      post _ _ _ := {emp}
      pre_smul _ _ _ _ _ := rfl
      post_smul _ _ _ _ _ _ := rfl }
  fresh _ := False
  ax _ _ _ _ := False

def noAx : CAx threads := fun _ _ _ _ => False

/-- One scheduler action followed by the recursive jump. -/
def body : Lbl sig [] (.prod .top (.arr .unit)) (.arr .unit) :=
  .lam (.op () .unit (.app (.snd .stoup) .unit))

/-- A closed loop with one recursive entry and no external exits. -/
def one : Reg sig [] .top := .app (.fix .top body) .unit

/-- The same loop with a second recursive entry that is never called. -/
def two : Reg sig [] .top :=
  .app (.fst (.fix .top (.pair (LTm.dropR (N := .arr .unit) body) (.snd (.snd .stoup))))) .unit

end SSA.Conservativity.Uniformity
