module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Local
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Syntax
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Rules

public section

namespace SSA.ExecutionComparison.Exchange.Proofs

open Nom Ref PrimitiveExchange
open SepAlg

private abbrev D := Der shared grades
private abbrev label (Γ : Ctx sig) (φ : Fx) : LTyR I Γ U := .arr .unit .top φ

variable {Γ : Ctx sig} {l : sig.LTy} {L : LTyR I Γ l}
    {ε : Set Generator} {φ : Fx}

private theorem jump {t : RTm I Γ l (.lab U)} {P : Assn I Γ}
    (h : D (.lab .part L t (label Γ φ))) (hle : φ.le (grades.fx (Γ := Γ) ε)) :
    D (.reg .part L (.app t .unit) P ε) :=
  .conseq (.app h .unit hle) (fun _ _ _ => Set.mem_univ _)

private theorem command {m : Mode} {c : Cmd} {r : RTm I (.sum .unit .unit :: Γ) l .reg}
    (hc : Generator.act (.cmd c) ∈ ε)
    (h : D (.reg m L.wk r .top ε)) :
    D (.reg m L (.op (Op.cmd c) .unit r) .top ε) := by
  apply Der.subEffectReg (ε := grades.seq (Γ := Γ) (grade c) ε)
  · refine Der.conseq
      (Der.op (Sg := shared) (𝓔 := grades) (L := L) (f := Op.cmd c) (F := .emp) (ε := ε) .unit .unit
        (.conseq h (fun _ _ _ => Set.mem_univ _))) ?_
    exact fun _ w _ => ⟨w, emp, Set.mem_univ _, rfl, join_emp w⟩
  · exact Set.union_subset (Set.singleton_subset_iff.mpr hc) (Set.Subset.refl _)

private theorem deriveLoop (hc : Generator.act (.cmd .tick) ∈ ε)
    (hle : φ.le (grades.fx (Γ := Γ) ε)) :
    D (.reg .part (label Γ φ)
      (.app (.fix .stoup (.lam (.op (Op.cmd .tick) .unit (.case (.var .z)
        (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit))))) .unit) .top ε) := by
  refine jump (φ := grades.fx (Γ := Γ) ε) (.fix .stoup (.lam (ε := ε) (command hc ?_)))
    ⟨id, id, id⟩
  apply Der.subEffectReg (ε := (ε ∪ ε : Set Generator))
  · refine Der.case (𝓔 := grades) (ε := ε) (ε' := ε) ?_ ?_
    · exact jump (.fst .stoup) hle
    · exact jump (.snd .stoup) ⟨id, id, id⟩
  · exact Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)

private theorem deriveCommit (hc : Generator.act (.cmd .seal) ∈ ε)
    (hle : φ.le (grades.fx (Γ := Γ) ε)) :
    D (.reg .part (label Γ φ) (.op (Op.cmd .seal) .unit (.exit .unit)) .top ε) :=
  command hc (jump .stoup hle)

private theorem pure_le (φ : Fx) : Fx.one.le φ := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

theorem loop_typed : Der shared grades (.reg .part exits loop .top (grade .tick)) :=
  deriveLoop rfl (pure_le _)

theorem commit_typed : Der shared grades (.reg .part exits commit .top (grade .seal)) :=
  deriveCommit rfl (pure_le _)

theorem done_typed : Der shared grades (.reg .part exits.wk.wk done
    (((Assn.top.wk).star (Assn.top.ren Ren.wk.lift)).star Assn.emp.wk.wk) grades.one) :=
  jump .stoup (pure_le _)

private abbrev both := grade .tick ∪ grade .seal

theorem before_typed :
    Der shared grades (.reg .part exits before inputs (grade .tick ∪ grade .seal : Set Generator)) := by
  refine .conseq (P := .top) (.sletReg (M := label [] (grades.fx (Γ := []) both))
    (.lam (ε := both) (.sletReg (M := label [.unit] (grades.fx (Γ := []) both))
      (.lam (ε := both) (jump .stoup (pure_le _))) ?_)) ?_) (fun _ _ _ => Set.mem_univ _)
  · exact deriveCommit (.inr rfl) ⟨id, id, id⟩
  · exact deriveLoop (.inl rfl) ⟨id, id, id⟩

theorem after_typed :
    Der shared grades (.reg .part exits after inputs (grade .tick ∪ grade .seal : Set Generator)) := by
  refine .conseq (P := .top) (.sletReg (M := label [] (grades.fx (Γ := []) both))
    (.lam (ε := both) (.sletReg (M := label [.unit] (grades.fx (Γ := []) both))
      (.lam (ε := both) (jump .stoup (pure_le _))) ?_)) ?_) (fun _ _ _ => Set.mem_univ _)
  · exact deriveLoop (.inl rfl) ⟨id, id, id⟩
  · exact deriveCommit (.inr rfl) ⟨id, id, id⟩

theorem grade_nb (c : Cmd) : grades.pred (Γ := []) .nb (grade c) := by
  rintro _ rfl
  trivial

theorem holds : EqReg exits before after inputs :=
  LocalOutcomes.m8 (L := exits) (F := Assn.emp) equiv names w1 w2 valid
    (fun _ _ _ _ e => e.1) exactFrame loop_typed commit_typed done_typed
    (grade_nb .tick) (grade_nb .seal)

theorem underivable : ¬ Der shared grades (.eqReg exits before after inputs) := by
  intro d
  have e := separating d
  simp only [judge, before, after, RTm.wk, term, term_ren] at e
  exact PrimitiveExchange.not_exchange e

end SSA.ExecutionComparison.Exchange.Proofs
