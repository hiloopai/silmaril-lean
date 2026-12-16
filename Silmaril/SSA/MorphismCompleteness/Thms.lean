module

public import Silmaril.SSA.MorphismCompleteness.Defs

import Silmaril.Proofs.SSA.MorphismCompleteness.Thms

/-!
# Relative completeness of nominal point tests

New proofs for Neel Krishnaswami's *ssa-v2*, assertions §6.4 and ideas §6.8.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness

open _root_.SSA Ref Nom

variable {X : Type*}

/-- On a safe computation, the test decides absence of the given outcome. -/
theorem excludes_some (U : Set X) (x : X) : excludes (some U) x ↔ x ∉ U :=
  Proofs.excludes_some U x

/-- The extra safety bit is essential off the typed domain. -/
theorem outcome_ext {d e : Option (Set X)} :
    d = e ↔ (d = none ↔ e = none) ∧ ∀ x, excludes d x ↔ excludes e x :=
  Proofs.outcome_ext

/-- A fault and a safe computation that can produce every outcome fail all point tests. -/
theorem fault_full (x : X) : excludes none x ↔ excludes (some Set.univ) x :=
  Proofs.fault_full x

/-- Testing only ordinary returns confuses blocking with divergence. -/
theorem missing_divergence (x : X) :
    excludes (some ∅) (some x) ↔ excludes (some {none}) (some x) :=
  Proofs.missing_divergence x

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}
    {L : LTyR I Γ l} {P : Assn I Γ} {r s : RTm I Γ l .reg}
    {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

/-- The point parameter must move with the environment and state. -/
theorem query_smul (h : I.M.Equivariant) (π : FinPerm N) (γ : I.env Γ) (w : W)
    (o : Outcome I l) :
    (γ, w, o) ∈ query P r → (π • γ, π • w, o.map (π • ·)) ∈ query P r :=
  Proofs.query_smul h π γ w o

/-- Exact decomposition of the port's framed equation, for all refined regions. -/
theorem eqReg_iff :
    EqReg L r s P ↔ TypReg L r P ∧ TypReg L s P ∧ query P r = query P s :=
  Proofs.eqReg_iff

/-- Records of labels are compared entry by entry. -/
theorem eqLab_iff :
    EqLab L t u M ↔ TypLab L t M ∧ TypLab L u M ∧ labQuery M t = labQuery M u :=
  Proofs.eqLab_iff

variable {sg : Specs I} {e : EffAlg I}

/-- Supply `Ref.Der.sound` at any model with valid specifications and equations. -/
theorem extReg_iff (sound : ∀ {j}, Der sg e j → j.Valid) :
    ExtReg sg e L r s P ↔ Typed sg e L r P ∧ Typed sg e L s P ∧ EqReg L r s P :=
  Proofs.extReg_iff sound

theorem extLab_iff (sound : ∀ {j}, Der sg e j → j.Valid) :
    ExtLab sg e L t u M ↔ Der sg e (.lab .part L t (M.set .none)) ∧
      Der sg e (.lab .part L u (M.set .none)) ∧ EqLab L t u M :=
  Proofs.extLab_iff sound

/-- For any fragment, typing completeness at the very same contract is necessary
and sufficient for completeness by a final (Ext). Necessity uses self-equations. -/
theorem complete_iff (F : RTm I Γ l .reg → Prop) :
    (∀ r s, F r → F s → EqReg L r s P → ExtReg sg e L r s P) ↔
      ∀ r, F r → TypReg L r P → Typed sg e L r P :=
  Proofs.complete_iff F

end Silmaril.SSA.MorphismCompleteness
