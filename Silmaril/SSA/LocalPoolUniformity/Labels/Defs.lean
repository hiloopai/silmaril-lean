module

public import Silmaril.SSA.LocalPoolUniformity.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Labels.Thms

/-! Closed label terms for a new counterexample to unrestricted
`fix-unif` in **Neel Krishnaswami**'s *ssa-v2*.
No term uses a ghost operation. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Labels

open Nom SepAlg Ref
open scoped ProdAlg Pool.PoolTraces.Uniformity

noncomputable section

abbrev nameTy : NameTy model () := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

abbrev threads : ThrModel model where
  Fml := Formula
  sem := sem
  sem_smul := equivSem
  lvl _ := 0
  lvl_smul _ _ := rfl
  tid := ()
  tidN := nameTy
  lck := ()
  lckN := nameTy

abbrev equality := EqSem.pool threads equivariant noInvent w1 localActions

abbrev key : lang.LTy := .arr (.base ())
abbrev unit : lang.LTy := .arr .unit

/-- Own just the counter in the base world. Thread tokens and the
obligation token are unrestricted. No effect guarantees are required. -/
def counter (A : lang.Ty) : LTyR threads.parts [] (.arr A) :=
  .arr A ⟨fun _ => {q | ∃ i, q.1.1 = clock i}, fun π _ _ ⟨i, hi⟩ =>
    ⟨i, (congrArg (π • ·) hi).trans (Subtype.ext (Prod.ext (NomSepAlg.smul_emp π) rfl))⟩⟩ Fx.none

abbrev M := counter (.base ())
abbrev K := counter .unit

/-- A fork transfers the freshly issued cell to a permanently blocked child. -/
def cellAtKey {Γ} : FmlIn threads (.base () :: Γ) :=
  ⟨fun γ => .inr γ.2, fun _ _ => rfl, 0, fun _ => rfl⟩

def impossible {Γ} : FmlIn threads Γ := ⟨fun _ => done, fun _ _ => rfl, 0, fun _ => rfl⟩

def child {Γ} : CTm threads Γ unit .reg :=
  .op Op.wait .unit (.abort (.var .z))

/-- The exit continuation is the identity. -/
def exit : CTm threads [] unit (.lab unit) := .stoup

/-- Send every input name to unit. -/
def erase : CTm threads [] unit (.lab key) := .lam (.app .stoup .unit)

/-- Request by the input key and feed back the fresh key, skipping the fork handle. -/
def source : CTm threads [] (.prod unit key) (.lab key) :=
  .lam (.op Op.issue (.inr (.var .z))
    (.fork cellAtKey impossible child (.app (.snd .stoup) (.var (.s .z)))))

/-- Request without a key and feed back unit. -/
def target : CTm threads [] (.prod unit unit) (.lab unit) :=
  .lam (.op Op.issue (.inl .unit)
    (.fork cellAtKey impossible child (.app (.snd .stoup) .unit)))

abbrev roundL := source.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))
abbrev roundR := erase.ssubst target
abbrev feedbackL := CTm.fix exit source
abbrev feedbackR := erase.ssubst (.fix exit target)

end

end SSA.LocalPoolUniformity.Labels
