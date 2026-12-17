module

import Silmaril.SSA.BasePreservation.WitnessPrograms.Example.Thms

/-! Public clients for witness binding in Neel Krishnaswami's base calculus. -/

open SSA SSA.Std SSA.Ref SSA.BasePreservation Escape WitnessPrograms

-- Bind a witness even when the stoup has more than one exit.
example {Γ : Ctx sig} {B : sig.Ty} {l : sig.LTy}
    {R : Assn (model ℕ) Γ} {H : Assn (model ℕ) (B :: Γ)} {L : LTyR (model ℕ) Γ l}
    {r : RTm (model ℕ) Γ l .reg} {t : RTm (model ℕ) (B :: Γ) l .reg}
    (h : HeapTypicality.Exact R) (incl : R.Entails H.ex) (e : Proven (.eqReg L.wk r.wk t H)) :
    Proven (.eqReg L r (run R H t) R) :=
  close (exact_cover h incl) e

-- A real input with no equivariant witness selector. Two distinct addresses are enough
-- to observe the difference between the two freshness requirements.
example : SepAlg.emp ∈ (Example.input ℕ).sat (((), 0), 1) :=
  (Example.inputs ℕ 0 1 _).mpr ⟨rfl, Nat.one_ne_zero⟩

example : SepAlg.emp ∈ (Example.test ℕ).sat (((((), 0), 1), 0), 1) :=
  (Example.test_iff ℕ 0 1 0 1 _).mpr ⟨rfl, rfl⟩

example (m : Mode) (ε : Fx) :
    ¬ Proven (.reg m (Example.full ℕ) (Example.alternate ℕ) (Example.input ℕ) ε) :=
  Example.no_full ℕ ⟨(((), 0), 1), SepAlg.emp, (Example.inputs ℕ 0 1 _).mpr ⟨rfl, Nat.one_ne_zero⟩⟩

-- Use just partial typing for the witness-dependent comparison program.
example : Proven (ProducerTest.fresh (Example.code ℕ)) :=
  WitnessPrograms.fresh (p := Example.code ℕ) (fun γ _ => Visibility.Example.visible ℕ γ)
    (Example.trial ℕ) (Example.covered ℕ) (Example.restricted ℕ).forgetReg (Example.equivalent ℕ)

#check WitnessPrograms.promote
#check WitnessPrograms.equation
#print axioms SSA.BasePreservation.WitnessPrograms.Example.comparison
#print axioms SSA.BasePreservation.WitnessPrograms.Example.no_full
