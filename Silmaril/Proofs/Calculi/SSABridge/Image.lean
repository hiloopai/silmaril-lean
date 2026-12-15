module

public import Silmaril.Calculi.SSABridge.Syntax.Thms

/-! Reconstruct intrinsic terms from exact typing. Generalizing to a variable
assignment lets the induction introduce binders without casting term scopes. -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs

open Isotope (BoundCtx)
open Isotope.LetIter.LocallyNameless

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}
  {n : Nat} {β : BoundCtx (Silmaril.Ty S.Base) n}

private theorem extend {r : Fin n → Fin Γ.length}
    (h : β.Ren (context Γ) r) (T : Silmaril.Ty S.Base) :
    (β.snoc T).Ren (context (sourceType T :: Γ)) (Tm.up r) := by
  rw [context, typeCode_sourceType]
  exact h.up T

private theorem represent {t : Tm Empty (Op S) n} {T : Silmaril.Ty S.Base}
    (d : HasType (Op S) .nil β t T) (r : Fin n → Fin Γ.length) (h : β.Ren (context Γ) r) :
    ∃ a : SSA.Tm S .imp Γ (sourceType T), toIter a = t.rename r := by
  induction d generalizing Γ with
  | @fv _ _ x => exact x.elim
  | @bv _ _ i =>
    obtain ⟨T, x, hx⟩ := index_surjective (r i)
    rw [← h i, ← hx, lookup_index, sourceType_typeCode]
    exact ⟨.var x, congrArg Tm.bv hx⟩
  | @op _ _ f a _ ih =>
    have arg := ih r h
    cases f with
    | pure p =>
      change ∃ v : SSA.Tm S .imp Γ (sourceType (typeCode (S.psrc p))), toIter v = a.rename r at arg
      change ∃ v : SSA.Tm S .imp Γ (sourceType (typeCode (S.ptrg p))), toIter v = .op (.pure p) (a.rename r)
      rw [sourceType_typeCode] at arg ⊢
      obtain ⟨v, hv⟩ := arg
      exact ⟨.pop p v, congrArg (Tm.op (Op.pure p)) hv⟩
    | imp f =>
      change ∃ v : SSA.Tm S .imp Γ (sourceType (typeCode (S.esrc f))), toIter v = a.rename r at arg
      change ∃ v : SSA.Tm S .imp Γ (sourceType (typeCode (S.etrg f))), toIter v = .op (.imp f) (a.rename r)
      rw [sourceType_typeCode] at arg ⊢
      obtain ⟨v, hv⟩ := arg
      exact ⟨.eop f v, congrArg (Tm.op (Op.imp f)) hv⟩
  | let₁ _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih r h
    obtain ⟨b, hb⟩ := ik _ (extend h _)
    exact ⟨.let_ a b, congrArg₂ Tm.let₁ ha hb⟩
  | unit => exact ⟨.unit, rfl⟩
  | pair _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih r h
    obtain ⟨b, hb⟩ := ik r h
    exact ⟨.pair a b, congrArg₂ Tm.pair ha hb⟩
  | let₂ _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih r h
    obtain ⟨b, hb⟩ := ik _ (extend (extend h _) _)
    exact ⟨.letpair a b, congrArg₂ Tm.let₂ ha hb⟩
  | inl _ ih =>
    obtain ⟨a, ha⟩ := ih r h
    exact ⟨.inl a, congrArg Tm.inl ha⟩
  | inr _ ih =>
    obtain ⟨b, hb⟩ := ih r h
    exact ⟨.inr b, congrArg Tm.inr hb⟩
  | case _ _ _ ih ik il =>
    obtain ⟨a, ha⟩ := ih r h
    obtain ⟨b, hb⟩ := ik _ (extend h _)
    obtain ⟨c, hc⟩ := il _ (extend h _)
    refine ⟨.case a b c, ?_⟩
    simp only [toIter, Tm.rename, hb, hc]
    exact congrArg (fun z => Tm.case z _ _) ha
  | abort _ ih =>
    obtain ⟨a, ha⟩ := ih r h
    exact ⟨.abort a, congrArg Tm.abort ha⟩
  | iter _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih r h
    obtain ⟨b, hb⟩ := ik _ (extend h _)
    exact ⟨.iter a b, congrArg₂ Tm.iter ha hb⟩

theorem toIter_image (t : Tm Empty (Op S) Γ.length) :
    (∃ a : SSA.Tm S .imp Γ A, toIter a = t) ↔ HasType (Op S) .nil (context Γ) t (typeCode A) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact toIter_typed a
  · intro d
    have h := represent d (fun i => i) (BoundCtx.Ren.id (context Γ))
    rw [sourceType_typeCode, Tm.rename_id] at h
    exact h

theorem pure_of_toIter (a : SSA.Tm S ε Γ A) (h : Pure false (toIter a)) :
    ∃ v : SSA.Tm S .pure Γ A, v.up = a := by
  induction a with
  | var x => exact ⟨.var x, by simp only [SSA.Tm.up]⟩
  | unit => exact ⟨.unit, by simp only [SSA.Tm.up]⟩
  | pop p a ih =>
    cases h with
    | op _ ha =>
      obtain ⟨v, rfl⟩ := ih ha
      exact ⟨.pop p v, by simp only [SSA.Tm.up]⟩
  | eop f a ih => cases h with | op hf _ => cases hf
  | let_ _ _ ih ik =>
    cases h with
    | let₁ ha hb =>
      obtain ⟨v, rfl⟩ := ih ha
      obtain ⟨w, rfl⟩ := ik hb
      exact ⟨.let_ v w, by simp only [SSA.Tm.up]⟩
  | pair _ _ ih ik =>
    cases h with
    | pair ha hb =>
      obtain ⟨v, rfl⟩ := ih ha
      obtain ⟨w, rfl⟩ := ik hb
      exact ⟨.pair v w, by simp only [SSA.Tm.up]⟩
  | letpair _ _ ih ik =>
    cases h with
    | let₂ ha hb =>
      obtain ⟨v, rfl⟩ := ih ha
      obtain ⟨w, rfl⟩ := ik hb
      exact ⟨.letpair v w, by simp only [SSA.Tm.up]⟩
  | inl _ ih =>
    cases h with
    | inl ha =>
      obtain ⟨v, rfl⟩ := ih ha
      exact ⟨.inl v, by simp only [SSA.Tm.up]⟩
  | inr _ ih =>
    cases h with
    | inr ha =>
      obtain ⟨v, rfl⟩ := ih ha
      exact ⟨.inr v, by simp only [SSA.Tm.up]⟩
  | case _ _ _ ih ik il =>
    cases h with
    | case ha hb hc =>
      obtain ⟨v, rfl⟩ := ih ha
      obtain ⟨w, rfl⟩ := ik hb
      obtain ⟨u, rfl⟩ := il hc
      exact ⟨.case v w u, by simp only [SSA.Tm.up]⟩
  | abort _ ih =>
    cases h with
    | abort ha =>
      obtain ⟨v, rfl⟩ := ih ha
      exact ⟨.abort v, by simp only [SSA.Tm.up]⟩
  | iter => cases h

theorem toIter_image_pure (t : Tm Empty (Op S) Γ.length) :
    (∃ a : SSA.Tm S .pure Γ A, toIter a = t) ↔
      HasType (Op S) .nil (context Γ) t (typeCode A) ∧ Pure false t := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨toIter_typed a, toIter_pure a⟩
  · rintro ⟨d, hp⟩
    obtain ⟨a, rfl⟩ := (toIter_image t).2 d
    obtain ⟨v, rfl⟩ := pure_of_toIter a hp
    exact ⟨v, (toIter_up v).symm⟩

end Silmaril.Calculi.SSABridge.Proofs
