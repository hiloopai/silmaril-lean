module

public import Silmaril.SSA.ResetSimulation.Cell.Thms

/-!
# A separating signature for defined M9

Neel Krishnaswami, ssa-v2 (80df7eaef18731316a51ccf036a32b6eb662b033),
base §4.9 and theory §3.12. See NOTICES/KrishnaswamiSSA.
New construction. The extra equation concerns only a single finite round.
-/

@[expose] public section

namespace SSA.ResetSeparation
open Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

inductive Token | empty | red | blue
deriving DecidableEq, Repr

instance : NomSepAlg ℕ Token where
  toNominal := Nominal.discrete ℕ Token
  emp := .empty
  Join x y z := (x = .empty ∧ y = z) ∨ (y = .empty ∧ x = z)
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_comm := Or.symm
  join_func := by grind
  join_cancel := by grind
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩|⟨rfl, rfl⟩) h
    · exact ⟨abc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, .inl ⟨rfl, rfl⟩, h⟩
  join_smul := fun _ _ _ _ h => h

theorem occupied {x y z : Token} (h : Join x y z) (hy : y ≠ .empty) :
    x = .empty ∧ y = z := h.resolve_right (fun w => hy w.1)

/-- The only real operation is the binary scheduler. Locations are names. -/
abbrev sig : Sig :=
  { Std.sig with
    POp := Empty, psrc := Empty.elim, ptrg := Empty.elim
    EOp := Unit, esrc := fun _ => .unit, etrg := fun _ => .sum .unit .unit }

abbrev base : sig.Base → Type := fun _ => ℕ

noncomputable section

abbrev machine : Machine ℕ (actSigOf sig base) Token where
  step _ w := some {Res.mk ∅ (.inl .unit, w), Res.mk ∅ (.inr .unit, w)}

abbrev I : Model ℕ sig Token where
  base := base
  pop := fun f => f.elim
  pop_smul := fun f => f.elim
  mach := machine
  sched :=
    { ch := ⟨(), .unit⟩
      l := .inl .unit
      r := .inr .unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName := id
  ofName_smul := fun _ _ => rfl

abbrev L : sig.LTy := .arr .unit
abbrev Bit : sig.Ty := .sum .unit .unit
variable {Γ : Ctx sig}

def Q : Assn I Γ := ⟨fun _ => {w | w ≠ .empty}, fun _ _ _ h => h⟩

abbrev M : LTyR I Γ L := inv .emp Q
abbrev R : LTyR I Γ (.prod L L) := .prod M M

/-- The refill returns left to exit or right to recur. -/
def code : RTm I Γ (.prod L L) .reg :=
  .exhale .unit Q (.inhale Bit Q (.case (.var .z)
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

def t : RTm I Γ (.prod L L) (.lab L) := .lam code

def loop : RTm I Γ L (.lab L) := .fix .stoup t

/-- Literal body of t_Q. -/
def after : RTm I [.unit] (.prod L L) .reg :=
  code.ssubst (RTm.pair (.fst .stoup) (hv Q (.snd .stoup)) :
    RTm I [] (.prod L L) (.lab (.prod L L))).wk

/-- The signature has precisely one loop-free equation. -/
inductive Schema : {Γ : Ctx sig} → {l : sig.LTy} → LTyR I Γ l →
    RTm I Γ l .reg → RTm I Γ l .reg → Assn I Γ → Prop
  | round : Schema R.wk after (RTm.havoc Q (.app (onBack Q t).wk (.var .z))) (Assn.emp.star Q)

def sg : Specs I where
  sp _ :=
    { G := .unit
      pre := fun _ _ => ∅
      post := fun _ _ _ => ∅
      pre_smul := fun _ _ _ _ h => h
      post_smul := fun _ _ _ _ _ h => h }
  fresh _ := False
  ax := Schema

def E : EffAlg I where
  E _ := Fx
  one := .one
  seq := Fx.both
  join := Fx.both
  star := id
  act _ _ := ⟨False, False, True⟩
  inhale := .none
  exhale := .detNb
  observe := .one
  new := .detNb
  par := .none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.has
  ro_act _ _ h := h.elim
  det_act _ _ h := h.elim
  not_inhale := Fx.not_has_none
  not_ro_exhale := id
  not_ro_new := id
  not_par := Fx.not_has_none

def substEff : BaseStructure.EffectSubst E where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl

end
end SSA.ResetSeparation
