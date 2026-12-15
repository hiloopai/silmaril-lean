module

public import Silmaril.SSA.CalculusInstitution.Enriched
public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms
import Silmaril.Proofs.SSA.CalculusInstitution.Enriched

/-! # EEC† duality and both fragments as institution comorphisms -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Enriched

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {M : ElgotModel V} {S T : Sig}

theorem restrict_dual (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).dual = restrict f I.dual :=
  Silmaril.Proofs.SSA.CalculusInstitution.Enriched.restrict_dual f I

theorem restrict_direct (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).toD = Freyd.restrict f I.toD :=
  Silmaril.Proofs.SSA.CalculusInstitution.Enriched.restrict_direct f I

theorem restrict_label (f : SigMap S T) (I : EEC.Interp T M) :
    (restrict f I).toL = Freyd.restrict f I.toL :=
  Silmaril.Proofs.SSA.CalculusInstitution.Enriched.restrict_label f I

theorem kform_iff (I : EEC.Interp S M) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t s : LTm S Γ L P) :
    I.interpC t.toCmp = I.interpC s.toCmp ↔ I.kform L P t.toCmp = I.kform L P s.toCmp :=
  Silmaril.Proofs.SSA.CalculusInstitution.Enriched.kform_iff I t s

/-- Equality of *full* label-fragment denotations is equivalent to equality in
the induced indexed Freyd interpretation. Kleisli forms are injective here. -/
theorem label_iff (I : EEC.Interp S M) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t s : LTm S Γ L P) :
    I.interpC t.toCmp = I.interpC s.toCmp ↔ I.toL.interpL t = I.toL.interpL s :=
  (kform_iff I t s).trans (eq_iff_of_heq (I.kform_toCmp t) (I.kform_toCmp s))

def Model.dual (B : Model.{v, u}) : Model.{v, u} := ⟨B.V, B.M.dual⟩
def Model.direct (B : Model.{v, u}) : World.{v, v, u} := ⟨B.V, B.M.KD⟩
def Model.label (B : Model.{v, u}) : World.{v, v, u} := ⟨B.V, B.M.KL⟩

def dualModels : interpretations (id : Model.{v, u} → _) ⟶ interpretations (id : Model.{v, u} → _) where
  app _ := ↾fun m => ⟨m.1.dual, m.2.dual⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro m
    exact congrArg (Sigma.mk m.1.dual) (restrict_dual f.unop m.2)

theorem dualModels_involution : dualModels.{v, u} ≫ dualModels = 𝟙 _ := by
  apply NatTrans.ext; funext S
  apply ConcreteCategory.hom_ext; intro m
  exact congrArg (Sigma.mk m.1) m.2.dual_dual

def directModels : interpretations (id : Model.{v, u} → _) ⟶
    Freyd.interpretations (id : World.{v, v, u} → _) where
  app _ := ↾fun m => ⟨m.1.direct, m.2.toD⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro m
    exact congrArg (Sigma.mk m.1.direct) (restrict_direct f.unop m.2)

def labelModels : interpretations (id : Model.{v, u} → _) ⟶
    Freyd.interpretations (id : World.{v, v, u} → _) where
  app _ := ↾fun m => ⟨m.1.label, m.2.toL⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro m
    exact congrArg (Sigma.mk m.1.label) (restrict_label f.unop m.2)

abbrev allVal := val (id : Model.{v, u} → _)
abbrev allCmp := cmp (id : Model.{v, u} → _)

/-- Dualize values and computation equations separately. For a computation
the result becomes the stoup and the stoup determines the new result. -/
def dualValue : Inst.CoHom allVal.{v, u}.inst allVal.{v, u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.Ctx.dv e.judgment.1, e.judgment.2.dv), e.lhs.dv, e.rhs.dv⟩)
    (Functor.whiskerRight dualModels typeToCat)
    (fun _ m e => m.as.2.interpV_dv_eq_iff e.lhs e.rhs)

def dualComputation : Inst.CoHom allCmp.{v, u}.inst allCmp.{v, u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.Ctx.dv e.judgment.1, some e.judgment.2.2.dc, EEC.Stoup.dc e.judgment.2.1),
      e.lhs.dc, e.rhs.dc⟩)
    (Functor.whiskerRight dualModels typeToCat)
    (fun _ m e => m.as.2.interpC_dc_eq_iff e.lhs e.rhs)

def embedDirect (ε : Eff) :
    Inst.CoHom (Freyd.iter.{v, v, u} ε).categorical.inst allCmp.{v, u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.ofCtx e.judgment.1, none, .F (EEC.ofTy e.judgment.2)), e.lhs.E, e.rhs.E⟩)
    (Functor.whiskerRight directModels typeToCat)
    (fun _ m e => eq_iff_of_heq (m.as.2.interpC_E e.lhs) (m.as.2.interpC_E e.rhs))

def embedLabel : Inst.CoHom Freyd.lab.{v, v, u}.categorical.inst allCmp.{v, u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.ofCtx e.judgment.1, some (EEC.ofLTy e.judgment.2.1).toC,
      EEC.ofCTy e.judgment.2.2), e.lhs.toCmp, e.rhs.toCmp⟩)
    (Functor.whiskerRight labelModels typeToCat)
    (fun _ m e => label_iff m.as.2 e.lhs e.rhs)

def embedPure : Inst.CoHom Freyd.pure.{v, v, u}.categorical.inst allVal.{v, u}.inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨(EEC.ofCtx e.judgment.1, EEC.ofTy e.judgment.2), e.lhs.toVal, e.rhs.toVal⟩)
    (Functor.whiskerRight labelModels typeToCat)
    (fun _ m e => eq_iff_of_heq (m.as.2.interpV_toL e.lhs) (m.as.2.interpV_toL e.rhs))

end Silmaril.SSA.CalculusInstitution.Enriched
