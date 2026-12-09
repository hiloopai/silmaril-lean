module

public import Silmaril.Semantics.SparcTso.Extension.Defs
public import Silmaril.Semantics.StrictOrderExtension.Thms

/-!
# SPARC TSO: one-step extension of TSO-consistent orders (proofs)

Proofs for `Silmaril.Semantics.SparcTso.Extension.Thms`: Prop. 2.4 (corrected and
literal finite forms) and Cor. 2.5 of arXiv:1711.00931v4.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Extension

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.StrictOrderExtension

universe u v w

variable {Loc : Type v} {Val : Type w} {P : Pomset.{u} (Act Loc Val)}
  {T : P.E → P.E → Prop} {σ : Loc → Option Val} {a b : P.E}

theorem isWrite_of_isWriteTo {l : Act Loc Val} {x : Loc} (h : l.IsWriteTo x) : l.IsWrite := by
  cases l <;> first | exact trivial | exact (h : False).elim

theorem tle_trans (h : TsoConsistent P T σ) {x y z : P.E} :
    TLe P T x y → TLe P T y z → TLe P T x z := by
  rintro (rfl | hxy) (rfl | hyz)
  · exact Or.inl rfl
  · exact Or.inr hyz
  · exact Or.inr hxy
  · exact Or.inr (h.trans hxy hyz)

theorem lt_of_lt_of_tle (h : TsoConsistent P T σ) {x y z : P.E} (hxy : T x y)
    (hyz : TLe P T y z) : T x z := by
  rcases hyz with rfl | hyz
  · exact hxy
  · exact h.trans hxy hyz

theorem extend_iff_transGen (h : TsoConsistent P T σ) {x y : P.E} :
    extend P T a b x y ↔ Relation.TransGen (fun x y => T x y ∨ (x = a ∧ y = b)) x y :=
  (transGen_iff_addPair (r := T) h.trans).symm

theorem extend_iff_of_write (h : TsoConsistent P T σ) (hw : WritesBelowBefore P T a b)
    {x y : P.E} (hx : (P.label x).IsWrite) : extend P T a b x y ↔ T x y :=
  addPair_iff_of_rel (r := T) h.trans (hw x hx)

theorem tle_extend_iff_of_write (h : TsoConsistent P T σ) (hw : WritesBelowBefore P T a b)
    {x y : P.E} (hx : (P.label x).IsWrite) : TLe P (extend P T a b) x y ↔ TLe P T x y := by
  unfold TLe
  rw [extend_iff_of_write h hw hx]

theorem tsoConsistent_extend (h : TsoConsistent P T σ) (hba : ¬ TLe P T b a)
    (hw : WritesBelowBefore P T a b) : TsoConsistent P (extend P T a b) σ := by
  have mono : ∀ x y, T x y → extend P T a b x y := fun _ _ h => Or.inl h
  refine
    { irrefl := addPair_irrefl (r := T) h.irrefl h.trans hba
      trans := fun h₁ h₂ => addPair_trans (r := T) h.trans h₁ h₂
      ordering := fun w w' hw hw' hne =>
        (h.ordering w w' hw hw' hne).imp (mono _ _) (mono _ _)
      value := ?_
      loadOp := fun r c hr hlt => mono _ _ (h.loadOp r c hr hlt)
      storeStore := fun w w' hw hw' hlt => mono _ _ (h.storeStore w w' hw hw' hlt)
      fork := fun a₁ a₂ a₃ h₁ h₂ h₃ => (h.fork a₁ a₂ a₃ h₁ h₂ h₃).imp (mono _ _) (mono _ _)
      join := fun a₁ a₂ a₃ h₁ h₂ h₃ => (h.join a₁ a₂ a₃ h₁ h₂ h₃).imp (mono _ _) (mono _ _) }
  intro r x v hr
  rcases h.value r x v hr with ⟨w, hwl, hwr, hmax, hpo⟩ | ⟨w, hwl, hwr, hmax, hrw⟩ |
      ⟨hT, hP, hσ⟩
  · have hwW : (P.label w).IsWrite := by rw [hwl]; trivial
    refine Or.inl ⟨w, hwl, (tle_extend_iff_of_write h hw hwW).2 hwr, fun w' hw' hw'r hww' => ?_,
      fun w' hw' hw'r => (hpo w' hw' hw'r).imp_right (mono _ _)⟩
    exact hmax w' hw' ((tle_extend_iff_of_write h hw (isWrite_of_isWriteTo hw')).1 hw'r)
      ((extend_iff_of_write h hw hwW).1 hww')
  · exact Or.inr (Or.inl ⟨w, hwl, hwr, hmax, mono _ _ hrw⟩)
  · exact Or.inr (Or.inr ⟨fun w hw' hwr =>
      hT w hw' ((tle_extend_iff_of_write h hw (isWrite_of_isWriteTo hw')).1 hwr), hP, hσ⟩)

theorem writesBelowBefore_of_prop24HypLe (h : TsoConsistent P T σ) (hba : ¬ TLe P T b a)
    (hyp : Prop24HypLe P T a b) : WritesBelowBefore P T a b := by
  rcases hyp with ⟨ma, mb, ⟨-, -, hmaxa⟩, ⟨-, hmb, -⟩, hle⟩ | hnone
  · intro w hw hwa
    rcases tle_trans h (tle_trans h (hmaxa w hw hwa) hle) hmb with rfl | hwb
    · exact absurd hwa hba
    · exact hwb
  · intro w hw hwa
    exact absurd hwa (hnone w hw)

theorem prop24HypLe_of_prop24Hyp (h : TsoConsistent P T σ)
    (hfin : {w | (P.label w).IsWrite ∧ TLe P T w a}.Finite) (hyp : Prop24Hyp P T a b) :
    Prop24HypLe P T a b := by
  rcases hyp with ⟨ma, mb, hma, hmb, hlt⟩ | hnone
  · exact Or.inl ⟨ma, mb, hma, hmb, Or.inr hlt⟩
  · refine Or.inr fun w hw hwa => hnone ?_
    obtain ⟨m, ⟨hmW, hma⟩, hmax⟩ :=
      exists_maximal_of_finite (r := T) h.irrefl h.trans hfin ⟨w, hw, hwa⟩
    refine ⟨m, hmW, hma, fun w' hw' hw'a => ?_⟩
    by_cases heq : w' = m
    · exact Or.inl heq
    · rcases h.ordering w' m hw' hmW heq with h' | h'
      · exact Or.inr h'
      · exact absurd h' (hmax w' ⟨hw', hw'a⟩)

theorem writesBelowBefore_or (h : TsoConsistent P T σ) (hab : TIncomparable P T a b) :
    WritesBelowBefore P T a b ∨ WritesBelowBefore P T b a := by
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.1 hcon
  simp only [WritesBelowBefore, not_forall] at h₁ h₂
  obtain ⟨w, hw, hwa, hwb⟩ := h₁
  obtain ⟨w', hw', hw'b, hw'a⟩ := h₂
  by_cases heq : w = w'
  · subst heq
    rcases hw'b with rfl | hw'b
    · exact hab.2 hwa
    · exact hwb hw'b
  · rcases h.ordering w w' hw hw' heq with h' | h'
    · exact hwb (lt_of_lt_of_tle h h' hw'b)
    · exact hw'a (lt_of_lt_of_tle h h' hwa)

theorem prop_2_4 (h : TsoConsistent P T σ) (hab : TIncomparable P T a b)
    (hyp : Prop24HypLe P T a b) : TsoConsistent P (extend P T a b) σ :=
  tsoConsistent_extend h hab.2 (writesBelowBefore_of_prop24HypLe h hab.2 hyp)

theorem prop_2_4_literal (h : TsoConsistent P T σ) (hab : TIncomparable P T a b)
    (hfin : {w | (P.label w).IsWrite ∧ TLe P T w a}.Finite) (hyp : Prop24Hyp P T a b) :
    TsoConsistent P (extend P T a b) σ :=
  prop_2_4 h hab (prop24HypLe_of_prop24Hyp h hfin hyp)

theorem exists_total_tsoConsistent [Finite P.E] (h : TsoConsistent P T σ) :
    ∃ T', TsoConsistent P T' σ ∧ (∀ x y, T x y → T' x y) ∧ Total T' := by
  refine exists_total_extension (fun T => TsoConsistent P T σ) ?_ T h
  intro T hT a b hne hab hba
  have hinc : TIncomparable P T a b :=
    ⟨fun h' => h'.elim hne hab, fun h' => h'.elim (fun e => hne e.symm) hba⟩
  rcases writesBelowBefore_or hT hinc with hw | hw
  · exact ⟨extend P T a b, tsoConsistent_extend hT hinc.2 hw, fun _ _ h => Or.inl h,
      Or.inl addPair_left_right⟩
  · exact ⟨extend P T b a, tsoConsistent_extend hT hinc.1 hw, fun _ _ h => Or.inl h,
      Or.inr addPair_left_right⟩

end Silmaril.Proofs.Semantics.SparcTso.Extension
