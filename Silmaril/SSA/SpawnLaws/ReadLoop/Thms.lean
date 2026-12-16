module

public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Read
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Typing
import Silmaril.Proofs.SSA.SpawnLaws.ReadLoop.Heap

/-! # Neel Krishnaswami’s §6.2 counterexample on terms -/

public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg
attribute [local instance] Machine.instNominalPUnit
variable (P : Assn I Γ) (γ : I.env Γ) (sg : Specs I)

/-- The child has the read-only effect and the empty exit in partial mode. -/
theorem readLoop_typed :
    Der sg (observationEffects I)
      (.reg .part (.arr .unit .emp Fx.one) (readLoop P) P (observationEffects I).one) :=
  Proofs.readLoop_typed P sg

/-- A derivable spawn transfers its entire part to the child. -/
theorem startLoop_typed :
    DerS sg (observationEffects I) (.arr .unit .emp Fx.one) (startLoop P) P :=
  Proofs.startLoop_typed P sg

/-- The main return carries the still-running child. -/
theorem startLoop_eq : (startLoop P).den γ = Machine.Sched.spawnR 𝔸 ((readLoop P).den γ) :=
  Proofs.startLoop_eq P γ

/-- The read loop is semantically read-only in every frame. -/
theorem readLoop_ro (hW : NomSepAlg.W1 𝔸 W) : I.M.Ro ((readLoop P).den γ) (P.sat γ) :=
  Proofs.readLoop_ro P γ hW

/-- Returning the resource to the main thread as well is unsound. -/
theorem not_valid_inv (h : W) (owns : h ∈ P.sat γ) (nonempty : emp ∉ P.sat γ) :
    ¬ ValidS (.arr .unit (Assn.emp.and P.wk) Fx.one) (startLoop P) P :=
  Proofs.not_valid_inv P γ h owns nonempty

/-- The erroneous postcondition admits a faulting continuation by the bottom rule. -/
theorem badRead_typed (hn : ∀ γ, emp ∉ P.sat γ) :
    DerS sg (observationEffects I) ((LTyR.arr .unit .emp Fx.one).wk)
      (.lift (badRead I (.unit :: Γ))) (Assn.emp.and P.wk) :=
  Proofs.badRead_typed P sg hn

/-- The sequential image never reaches that continuation. -/
theorem serial_badProgram (hW : NomSepAlg.W1 𝔸 W) {h f w : W} (hh : h ∈ P.sat γ) (hj : Join h f w) :
    I.M.Diverges ((serialS (badProgram P)).den γ) w ∧
      ¬ I.M.Faults ((serialS (badProgram P)).den γ) w ∧
      ∀ o, ¬ I.M.ExitsTo ((serialS (badProgram P)).den γ) w o :=
  Proofs.serial_badProgram P γ hW hh hj

/-- Choosing the main thread reaches its fault in the closed program. -/
theorem concurrent_badProgram (w : W) :
    I.M.Faults (Machine.Sched.close ((badProgram P).den γ)) w :=
  Proofs.concurrent_badProgram P γ w

/-- A concrete singleton heap and points-to predicate witness the separation. -/
theorem heap_counterexample :
    ∃ (S : Sig) (I : Model ℕ S (Heap ℕ)) (Γ : Ctx S) (P : Assn I Γ) (γ : I.env Γ) (h : Heap ℕ),
      h ∈ P.sat γ ∧ (∀ δ, SepAlg.emp ∉ P.sat δ) ∧
      I.M.Ro ((readLoop P).den γ) (P.sat γ) ∧
      ¬ ValidS (.arr .unit (Assn.emp.and P.wk) Fx.one) (startLoop P) P ∧
      I.M.Diverges ((serialS (badProgram P)).den γ) h ∧
      ¬ I.M.Faults ((serialS (badProgram P)).den γ) h ∧
      I.M.Faults (Machine.Sched.close ((badProgram P).den γ)) h :=
  Proofs.heap_counterexample

end Silmaril.SSA.SpawnLaws
