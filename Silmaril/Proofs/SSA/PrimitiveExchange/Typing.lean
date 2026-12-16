module

public import Silmaril.SSA.PrimitiveExchange.Typing.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.Proofs.SSA.PrimitiveExchange.Rules
import Silmaril.Proofs.SSA.PrimitiveExchange.Loop

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg

private abbrev D := Der specs effects
private abbrev label (Γ : Ctx sig) (φ : Fx) : LTyR model Γ U := .arr .unit .top φ

variable {Γ : Ctx sig} {l : sig.LTy} {L : LTyR model Γ l}
    {ε : Set Generator} {φ : Fx}

private theorem jump {t : RTm model Γ l (.lab U)} {P : Assn model Γ}
    (h : D (.lab .part L t (label Γ φ))) (hle : φ.le (effects.fx (Γ := Γ) ε)) :
    D (.reg .part L (.app t .unit) P ε) :=
  .conseq (.app h .unit hle) (fun _ _ _ => Set.mem_univ _)

private theorem command {m : Mode} {c : Cmd} {r : RTm model (.sum .unit .unit :: Γ) l .reg}
    (hc : Generator.act (.cmd c) ∈ ε)
    (h : D (.reg m L.wk r .top ε)) :
    D (.reg m L (.op (Op.cmd c) .unit r) .top ε) := by
  apply Der.subEffectReg (ε := effects.seq (Γ := Γ) (grade c) ε)
  · refine Der.conseq
      (Der.op (Sg := specs) (𝓔 := effects) (L := L) (f := Op.cmd c) (F := .emp) (ε := ε) .unit .unit
        (.conseq h (fun _ _ _ => Set.mem_univ _))) ?_
    exact fun _ w _ => ⟨w, emp, Set.mem_univ _, rfl, join_emp w⟩
  · exact Set.union_subset (Set.singleton_subset_iff.mpr hc) (Set.Subset.refl _)

private theorem deriveLoop (hc : Generator.act (.cmd .tick) ∈ ε)
    (hle : φ.le (effects.fx (Γ := Γ) ε)) :
    D (.reg .part (label Γ φ)
      (.app (.fix .stoup (.lam (.op (Op.cmd .tick) .unit (.case (.var .z)
        (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit))))) .unit) .top ε) := by
  refine jump (φ := effects.fx (Γ := Γ) ε) (.fix .stoup (.lam (ε := ε) (command hc ?_)))
    ⟨id, id, id⟩
  apply Der.subEffectReg (ε := (ε ∪ ε : Set Generator))
  · refine Der.case (𝓔 := effects) (ε := ε) (ε' := ε) ?_ ?_
    · exact jump (.fst .stoup) hle
    · exact jump (.snd .stoup) ⟨id, id, id⟩
  · exact Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)

private theorem deriveCommit (hc : Generator.act (.cmd .seal) ∈ ε)
    (hle : φ.le (effects.fx (Γ := Γ) ε)) :
    D (.reg .part (label Γ φ) (.op (Op.cmd .seal) .unit (.exit .unit)) .top ε) :=
  command hc (jump .stoup hle)

private theorem pure_le (φ : Fx) : Fx.one.le φ := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

theorem runCmd_typed (c : Cmd) :
    Der specs effects (.reg .tot (.arr (.sum .unit .unit) .top Fx.one) (runCmd c) .top (grade c)) := by
  refine command rfl ?_
  exact .conseq (.app .stoup (.var .z) (pure_le _)) (fun _ _ _ => Set.mem_univ _)

theorem loop_typed : Der specs effects (.reg .part exits loop .top (grade .tick)) :=
  deriveLoop rfl (pure_le _)

theorem commit_typed : Der specs effects (.reg .part exits commit .top (grade .seal)) :=
  deriveCommit rfl (pure_le _)

theorem done_typed : Der specs effects (.reg .part exits.wk.wk done
    (((Assn.top.wk).star (Assn.top.ren Ren.wk.lift)).star Assn.emp.wk.wk) effects.one) :=
  jump .stoup (pure_le _)

private abbrev both := grade .tick ∪ grade .seal

theorem before_typed :
    Der specs effects (.reg .part exits before inputs (grade .tick ∪ grade .seal : Set Generator)) := by
  refine .conseq (P := .top) (.sletReg (M := label [] (effects.fx (Γ := []) both))
    (.lam (ε := both) (.sletReg (M := label [.unit] (effects.fx (Γ := []) both))
      (.lam (ε := both) (jump .stoup (pure_le _))) ?_)) ?_) (fun _ _ _ => Set.mem_univ _)
  · exact deriveCommit (.inr rfl) ⟨id, id, id⟩
  · exact deriveLoop (.inl rfl) ⟨id, id, id⟩

theorem after_typed :
    Der specs effects (.reg .part exits after inputs (grade .tick ∪ grade .seal : Set Generator)) := by
  refine .conseq (P := .top) (.sletReg (M := label [] (effects.fx (Γ := []) both))
    (.lam (ε := both) (.sletReg (M := label [.unit] (effects.fx (Γ := []) both))
      (.lam (ε := both) (jump .stoup (pure_le _))) ?_)) ?_) (fun _ _ _ => Set.mem_univ _)
  · exact deriveLoop (.inl rfl) ⟨id, id, id⟩
  · exact deriveCommit (.inr rfl) ⟨id, id, id⟩

theorem grade_nb (c : Cmd) : effects.pred (Γ := []) .nb (grade c) := by
  rintro _ rfl
  trivial

theorem independent (a b : Cmd) : Independent (grade a) (grade b) :=
  ⟨fun _ h => ⟨.cmd a, h.symm⟩, fun _ h => ⟨.cmd b, h.symm⟩⟩

theorem sound {j : Judg model effects} (h : Der specs effects j) : j.Valid :=
  Der.sound equivariant noInvent w1 w2 specs_valid rules_valid h

theorem inputs_sat (w : State) : w ∈ inputs.sat PUnit.unit :=
  ⟨w, emp, ⟨w, emp, Set.mem_univ _, Set.mem_univ _, join_emp w⟩, rfl, join_emp w⟩

theorem different_outcomes :
    model.M.out (before.den PUnit.unit) ⟨0⟩ ≠ model.M.out (after.den PUnit.unit) ⟨0⟩ := by
  intro h
  have ht := (sound before_typed PUnit.unit).triple
  have safe := (ht ⟨0⟩ (inputs_sat _) _ _ (join_emp _)).1
  exact after_finite _ (((Machine.out_eq_iff.mp h).2 safe).2.mp before_infinite)

theorem not_exchange : ¬ EqReg exits before after inputs :=
  fun h => different_outcomes (h.2.2 PUnit.unit _ (inputs_sat _) _ _ (join_emp _))

theorem not_derivable : ¬ Der specs effects (.eqReg exits before after inputs) :=
  fun d => not_exchange (sound d)

theorem not_i9 : ¬ LocalOutcomes.I9 specs := by
  intro h
  have r := LocalOutcomes.region equivariant noInvent w1 w2 specs_valid
    rules_valid h loop_typed (grade_nb .tick)
  exact not_framed ((LocalOutcomes.localAt_iff_framed w1).1 (r PUnit.unit ⟨0⟩ (Set.mem_univ _)))

end SSA.PrimitiveExchange.Proofs
