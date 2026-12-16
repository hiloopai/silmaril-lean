module

public import Silmaril.Calculi.CompiledInstitution.Thms

public section
namespace Silmaril.SSA.CompiledInstitution.Proofs
open _root_.SSA (Sig Eff Ctx Tm)
open Calculi.SSABridge
open Isotope.LetIter.LocallyNameless (Derivation)

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

private theorem var_inj (x y : _root_.SSA.Var Γ A) (h : index x = index y) : x = y := by
  induction x with
  | z => cases y <;> first | rfl | cases congrArg Fin.val h
  | s x ih =>
    cases y with
    | z => cases congrArg Fin.val h
    | s y => exact congrArg _ (ih y (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

private theorem type_inj {A B : S.Ty} (h : typeCode A = typeCode B) : A = B := by
  simpa using congrArg sourceType h

theorem derivation_inj {B : S.Ty} (a : Tm S ε Γ A) (b : Tm S ε Γ B) (h : A = B)
    (spelled : toIter a = toIter b) (hd : HEq (derivation a) (derivation b)) :
    HEq a b := by
  induction a generalizing B <;> cases b <;> simp only [toIter, reduceCtorEq] at spelled
  case var.var => cases h; cases var_inj _ _ (Isotope.LetIter.LocallyNameless.Tm.bv.inj spelled); rfl
  all_goals first | rfl | (simp only [derivation] at hd; grind only [type_inj])

/-- Generalize the input context to cross one or two native binders.
The output type is recovered even for unused summands. -/
private theorem realizable {n : Nat} {β : Isotope.BoundCtx (Ty S.Base) n}
    {t : Iter S n} {T : Ty S.Base} (d : Derivation (Op S) .nil β t T)
    (hn : n = Γ.length) (hb : HEq β (context Γ)) :
    ∃ a : Tm S .imp Γ (sourceType T), HEq (toIter a) t ∧ HEq (derivation a) d := by
  induction d generalizing Γ <;> subst_vars
  case fv x _ _ => exact x.elim
  case bv i =>
    obtain ⟨A, x, rfl⟩ := index_surjective i
    rw [show sourceType ((context Γ).get (index x)) = A by simp [lookup_index]]
    refine ⟨.var x, .rfl, ?_⟩
    exact eqRec_heq _ _
  case unit => exact ⟨.unit, .rfl, .rfl⟩
  case' let₁ A B _ _ _ _ ia ib =>
    obtain ⟨a, ta, da⟩ := ia (Γ := Γ) rfl .rfl
    obtain ⟨b, tb, db⟩ := ib (Γ := sourceType A :: Γ) rfl (by simp [context])
    refine ⟨.let_ a b, ?_, ?_⟩
  case' op f t d ih =>
    have arg := ih (Γ := Γ) rfl .rfl
    cases f
    case' pure p =>
      rw [show sourceType (instrSrc (Op.pure p)) = S.psrc p from sourceType_typeCode _] at arg
      rw [show sourceType (instrTrg (Op.pure p)) = S.ptrg p from sourceType_typeCode _]
      obtain ⟨a, ta, da⟩ := arg
      refine ⟨.pop p a, ?_, ?_⟩
    case' imp f =>
      rw [show sourceType (instrSrc (Op.imp f)) = S.esrc f from sourceType_typeCode _] at arg
      rw [show sourceType (instrTrg (Op.imp f)) = S.etrg f from sourceType_typeCode _]
      obtain ⟨a, ta, da⟩ := arg
      refine ⟨.eop f a, ?_, ?_⟩
  case' pair _ _ _ _ _ _ ia ib =>
    obtain ⟨a, ta, da⟩ := ia (Γ := Γ) rfl .rfl
    obtain ⟨b, tb, db⟩ := ib (Γ := Γ) rfl .rfl
    refine ⟨.pair a b, ?_, ?_⟩
  case' let₂ A B C _ _ _ _ ia ib =>
    rw [show sourceType (product A B) = .prod (sourceType A) (sourceType B) from rfl] at ia
    obtain ⟨a, ta, da⟩ := ia (Γ := Γ) rfl .rfl
    obtain ⟨b, tb, db⟩ := ib (Γ := sourceType B :: sourceType A :: Γ) rfl (by simp [context])
    refine ⟨.letpair a b, ?_, ?_⟩
  case' inl _ _ _ _ ih =>
    obtain ⟨a, ta, da⟩ := ih (Γ := Γ) rfl .rfl
    refine ⟨.inl a, ?_, ?_⟩
  case' inr _ _ _ _ ih =>
    obtain ⟨a, ta, da⟩ := ih (Γ := Γ) rfl .rfl
    refine ⟨.inr a, ?_, ?_⟩
  case' abort _ _ _ ih =>
    rw [show sourceType (empty : Ty S.Base) = .zero from rfl] at ih
    obtain ⟨a, ta, da⟩ := ih (Γ := Γ) rfl .rfl
    refine ⟨.abort a, ?_, ?_⟩
  case' case A B C _ _ _ _ _ _ ie il ir =>
    rw [show sourceType (coprod A B) = .sum (sourceType A) (sourceType B) from rfl] at ie
    obtain ⟨e, te, de⟩ := ie (Γ := Γ) rfl .rfl
    obtain ⟨l, tl, dl⟩ := il (Γ := sourceType A :: Γ) rfl (by simp [context])
    obtain ⟨r, tr, dr⟩ := ir (Γ := sourceType B :: Γ) rfl (by simp [context])
    refine ⟨.case e l r, ?_, ?_⟩
  case' iter A B _ _ _ _ ia ib =>
    rw [show sourceType (coprod B A) = .sum (sourceType B) (sourceType A) from rfl] at ib
    obtain ⟨a, ta, da⟩ := ia (Γ := Γ) rfl .rfl
    obtain ⟨b, tb, db⟩ := ib (Γ := sourceType A :: Γ) rfl (by simp [context])
    refine ⟨.iter a b, ?_, ?_⟩
  all_goals simp only [toIter, derivation]; grind only [= typeCode_sourceType, = context]

private theorem derivation_up (v : Tm S .pure Γ A) :
    HEq (derivation (v.up (ε := .imp))) (derivation v) := by
  fun_induction v.up (ε := .imp) <;> simp only [derivation] <;> grind only [= toIter_up]

theorem realize {t : Iter S Γ.length} (d : Derivation (Op S) .nil (context Γ) t (typeCode A))
    (h : ε = .pure → Isotope.LetIter.LocallyNameless.Pure false t) :
    ∃ a : Tm S ε Γ A, toIter a = t ∧ HEq (derivation a) d := by
  have q := realizable (Γ := Γ) d rfl .rfl
  rw [sourceType_typeCode] at q
  obtain ⟨a, ha, da⟩ := q
  cases ε
  · obtain ⟨v, rfl⟩ := pure_of_toIter a ((eq_of_heq ha).symm ▸ h rfl)
    exact ⟨v, (toIter_up v).symm.trans (eq_of_heq ha), (derivation_up v).symm.trans da⟩
  · exact ⟨a, eq_of_heq ha, da⟩

end Silmaril.SSA.CompiledInstitution.Proofs
