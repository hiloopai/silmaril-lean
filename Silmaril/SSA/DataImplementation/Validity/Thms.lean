module

public import Silmaril.SSA.DataImplementation.Validity.Defs

import Silmaril.Proofs.SSA.DataImplementation.Validity

/-! Compare both exact semantic equation judgments and characterize validity of the reduct. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom Machine SepAlg ImplementationMaps Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}


variable (V : Values F I J) (C : Calls F J) {Γ : Ctx S} {l k : S.LTy}

theorem label_at (L : LTyR I Γ l) (γ : J.env (F.ctx Γ)) (x : J.lab (F.lab l)) :
    L.at (V.env Γ γ) (V.lab l x) = (V.label L).at γ x :=
  Proofs.label_at V L γ x

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant) (hi : J.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) {L : LTyR I Γ l} {P : Assn I Γ} {M : LTyR I Γ k}

include red hm hi hw in
theorem region_typ_iff {r : RTm I Γ l .reg} (hr : Sequential r) (safe : SafeReg r P) :
    TypReg L r P ↔ TypReg (V.label L) (V.term C r) (V.assn P) :=
  Proofs.region_typ_iff V C red hm hi hw hr safe

include red hm hi hw in
theorem label_typ_iff {t : RTm I Γ l (.lab k)} (ht : Sequential t) (safe : SafeLab t M) :
    TypLab L t M ↔ TypLab (V.label L) (V.term C t) (V.label M) :=
  Proofs.label_typ_iff V C red hm hi hw ht safe

include red hm hi hw in
theorem region_eq_iff {r s : RTm I Γ l .reg} (hr : Sequential r) (hs : Sequential s)
    (sr : SafeReg r P) (ss : SafeReg s P) :
    EqReg L r s P ↔ EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P) :=
  Proofs.region_eq_iff V C red hm hi hw hr hs sr ss

include red hm hi hw in
theorem label_eq_iff {t v : RTm I Γ l (.lab k)} (ht : Sequential t) (hv : Sequential v)
    (st : SafeLab t M) (sv : SafeLab v M) :
    EqLab L t v M ↔ EqLab (V.label L) (V.term C t) (V.term C v) (V.label M) :=
  Proofs.label_eq_iff V C red hm hi hw ht hv st sv

variable {U : Specs I} {Z : Specs J} {D : EffAlg J}

include red in
theorem reduct_valid (m : ValidModel Z) (act : ∀ f, V.OpenContract C Z D U f)
    (ax : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P →
      Sequential r ∧ Sequential s ∧ SafeReg r P ∧ SafeReg s P ∧
      EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P)) : ValidModel U :=
  Proofs.reduct_valid V C red m act ax

variable {V C} {E : EffAlg I} {G : DataImplementation.Effects V E D}

theorem axiom_image (H : DataImplementation.Rules G C U Z) (m : ValidModel Z) {r s : RTm I Γ l .reg}
    (h : U.ax L r s P) : EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P) :=
  Proofs.axiom_image H m h

include red in
theorem model_iff_safe (H : DataImplementation.Rules G C U Z) (m : ValidModel Z)
    (nb : ∀ f, (C f).IsCode → E.pred .nb (E.act f (input U f)))
    (seq : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → Sequential r ∧ Sequential s) :
    ValidModel U ↔ ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → SafeReg r P ∧ SafeReg s P :=
  Proofs.model_iff_safe red H m nb seq

end SSA.Ref.DataImplementation.Values
