module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements.Defs
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Thms
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Judgements.Lower

/-! The existing versioning comorphism is invertible on the existing same-model
sentence quotients, even when target contexts contain nonzero input versions. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.LambdaRTL.Institution Silmaril.SSA.LambdaRTL.Quotient

variable {V L F G : Type} [DecidableEq V] [Infinite V]

theorem lower_map (h : F → G) (j : SSAJudgement (V × ℕ) L F) :
    lower (j.map h) = (lower j).map h :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Judgements.lower_map h j

variable [DecidableEq L] {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type}

/-- Every assignment on the joint support extends to a store on the fresh registers. -/
theorem lower_sat (R : M (L × α) → M (L × α) → Prop) (m : Model F M α)
    (j : SSAJudgement (V × ℕ) L F) :
    (∀ σ, R ((lower j).lhs.evalObs m σ) ((lower j).rhs.evalObs m σ)) ↔
      ∀ ρ, R (j.lhs.evalSSA m ρ) (j.rhs.evalSSA m ρ) :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Judgements.lower_sat R m j

variable (V L M α) (R : M (L × α) → M (L × α) → Prop)

/-- The reverse raw comorphism is natural even before taking the quotient. -/
noncomputable def lowerCoHom : Inst.CoHom (ssaL (V × ℕ) L M α R) (rtlObsL V L M α R) where
  Φ := 𝟭 Sig
  ρ :=
    { app _ := ⟨lower, 𝟭 _, fun m j => lower_sat R m.as.val j⟩
      naturality _ _ h := Room.hom_ext (funext fun j => lower_map h j) rfl }

theorem quot_id {A : Room.{0, 0, 0}} (f : A ⟶ A) (h : f.mod = 𝟭 _) :
    Corridor.quot f = 𝟙 (Room.quot A) := by
  apply Room.hom_ext _ h
  funext q; induction q using Quotient.ind with
  | _ j => exact Quotient.sound fun m => by simpa only [h, Functor.id_obj] using f.sat m j

noncomputable def roomIso (S : Sig) :
    Room.quot (rtlObsLRoom V L M α R S) ≅ Room.quot (ssaLRoom (V × ℕ) L M α R S) where
  hom := Corridor.quot ((versionCoHom V L M α R).ρ.app S)
  inv := Corridor.quot ((lowerCoHom V L M α R).ρ.app S)
  hom_inv_id := (quotFunctor.map_comp _ _).symm.trans (quot_id _ rfl)
  inv_hom_id := (quotFunctor.map_comp _ _).symm.trans (quot_id _ rfl)

/-- The forward natural transformation is the descent of versionCoHom. -/
noncomputable def quotientIso :
    (Inst.quot (rtlObsL V L M α R)).I ≅ (Inst.quot (ssaL (V × ℕ) L M α R)).I :=
  NatIso.ofComponents (roomIso V L M α R) fun {_ _} h =>
    (CoHom.quot (versionCoHom V L M α R)).ρ.naturality h

theorem quotientIso_hom :
    (inCoIns (quotientIso V L M α R)).hom = CoHom.quot (versionCoHom V L M α R) := rfl

theorem quotientIso_inv :
    (inCoIns (quotientIso V L M α R)).inv = CoHom.quot (lowerCoHom V L M α R) := rfl

omit [Infinite V] in
/-- The original RTL satisfaction predicate can also be tested by forward CFG execution. -/
theorem rtl_sat_execute (S : Sig) (m : Discrete (LawfulModel M α S.ops)) (j : Judgement V L S.ops) :
    (rtlObsLRoom V L M α R S).Sat m j ↔
      ∀ σ, R (execute m.as.1 j.lhs σ) (execute m.as.1 j.rhs σ) := by
  simp only [rtlObsLRoom, execute_eq_evalObs]

omit [Infinite V] in
/-- This applies to any SSA context and register alphabet, including nonzero inputs. -/
theorem ssa_sat_execute (S : Sig) (m : Discrete (LawfulModel M α S.ops)) (j : SSAJudgement V L S.ops) :
    (ssaLRoom V L M α R S).Sat m j ↔
      ∀ ρ, R (execute m.as.1 j.lhs ρ) (execute m.as.1 j.rhs ρ) := by
  simp only [ssaLRoom, execute_eq_evalSSA _ j.lhs_ssa, execute_eq_evalSSA _ j.rhs_ssa]

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements
