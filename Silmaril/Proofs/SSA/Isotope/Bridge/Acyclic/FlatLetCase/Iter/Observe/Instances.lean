module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms

/-! # Proofs: open equivalence from finitely many closed instances -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Instances

open LetIter.LocallyNameless renaming Tm → ITm

variable {ν Φ : Type}

section Syntax

theorem rename_eq_bsubst {n m : Nat} (ρ : Fin n → Fin m) (t : ITm ν Φ n) :
    ITm.rename ρ t = ITm.bsubst (fun i => .bv (ρ i)) t :=
  (ITm.bsubst_bv_eq_rename ρ t).symm

/-- Opening an inserted slot with the newest variable is the identity. -/
theorem instantiate_underBinder_bv {n : Nat} (t : ITm ν Φ (n + 1)) :
    ITm.instantiate (ITm.underBinder t) (.bv 0) = t := by
  unfold ITm.instantiate ITm.underBinder
  rw [rename_eq_bsubst, ITm.bsubst_comp]
  conv => rhs; rw [← ITm.bsubst_id t]
  refine ITm.bsubst_congr (fun i => ?_) t
  refine Fin.cases rfl (fun j => rfl) i

/-- Opening an inserted slot with a weakened term weakens the opening. -/
theorem instantiate_underBinder_lift {n : Nat} (t : ITm ν Φ (n + 1)) (w : ITm ν Φ n) :
    ITm.instantiate (ITm.underBinder t) (ITm.lift w) = ITm.lift (ITm.instantiate t w) := by
  simp only [ITm.instantiate, ITm.underBinder, ITm.lift, rename_eq_bsubst, ITm.bsubst_comp]
  refine ITm.bsubst_congr (fun i => ?_) t
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ITm.bsubst]

/-- `t` with its newest variable replaced by `inj (bv 0)`, one level up. -/
def plug {n : Nat} (inj : ITm ν Φ (n + 1) → ITm ν Φ (n + 1)) (t : ITm ν Φ (n + 1)) : ITm ν Φ (n + 1) :=
  ITm.bsubst (Fin.cases (inj (.bv 0)) (fun i => .bv i.succ)) t

theorem instantiate_underBinder_underBinder {n : Nat} (inj : ∀ {m}, ITm ν Φ m → ITm ν Φ m)
    (hinj : ∀ {m k} (σ : Fin m → ITm ν Φ k) (a : ITm ν Φ m), ITm.bsubst σ (inj a) = inj (ITm.bsubst σ a))
    (t : ITm ν Φ (n + 1)) :
    ITm.instantiate (ITm.underBinder (ITm.underBinder t)) (inj (.bv 0)) =
      ITm.underBinder (plug inj t) := by
  simp only [ITm.instantiate, ITm.underBinder, plug, rename_eq_bsubst, ITm.bsubst_comp]
  refine ITm.bsubst_congr (fun i => ?_) t
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ITm.bsubst, hinj]

theorem instantiate_plug {n : Nat} (inj : ∀ {m}, ITm ν Φ m → ITm ν Φ m)
    (hinj : ∀ {m k} (σ : Fin m → ITm ν Φ k) (a : ITm ν Φ m), ITm.bsubst σ (inj a) = inj (ITm.bsubst σ a))
    (t : ITm ν Φ (n + 1)) (w : ITm ν Φ n) :
    ITm.instantiate (plug inj t) w = ITm.instantiate t (inj w) := by
  simp only [ITm.instantiate, plug, ITm.bsubst_comp]
  refine ITm.bsubst_congr (fun i => ?_) t
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ITm.bsubst, hinj]


theorem instantiate_lift {n : Nat} (t : ITm ν Φ n) (a : ITm ν Φ n) : ITm.instantiate (ITm.lift t) a = t := by
  simp only [ITm.instantiate, ITm.lift, rename_eq_bsubst, ITm.bsubst_comp]
  conv => rhs; rw [← ITm.bsubst_id t]
  refine ITm.bsubst_congr (fun i => ?_) t
  rfl

section Typed

open LetIter.LocallyNameless (Equiv AbortEquiv HasType Pure PureTypedSubst Refinement)

variable {α ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "IHT" => HasType Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "EQ" => Equiv pe (Ctx.nil : Ctx Empty (Ty α))
local notation "AE" => AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α))

/-- Replace the newest variable by a pure term it equals. -/
theorem split_var {n : Nat} {β : BoundCtx (Ty α) n} {A T : Ty α} {w : ITm Empty Φ n} {t : ITm Empty Φ (n + 1)}
    (hw : IHT β w A) (hpw : Pure pe w) (E : EQ (β.snoc A) (.bv 0) (ITm.lift w) A) (ht : IHT (β.snoc A) t T) :
    EQ (β.snoc A) t (ITm.lift (ITm.instantiate t w)) T := by
  have h1 : EQ (β.snoc A) (.let₁ (.bv 0) (ITm.underBinder t)) (ITm.instantiate (ITm.underBinder t) (.bv 0)) T :=
    Equiv.letBeta .bv .bv ht.underBinder
  rw [instantiate_underBinder_bv] at h1
  have h2 : EQ (β.snoc A) (.let₁ (.bv 0) (ITm.underBinder t)) (.let₁ (ITm.lift w) (ITm.underBinder t)) T :=
    .let₁ E (.refl ht.underBinder)
  have h3 := Equiv.letBeta (pureEff := pe) hpw.lift (hw.lift (B := A)) (ht.underBinder (X := A))
  rw [instantiate_underBinder_lift] at h3
  exact h1.symm.trans (h2.trans h3)

theorem weaken_lift {n : Nat} {β : BoundCtx (Ty α) n} {A T : Ty α} {a b : ITm Empty Φ n} (h : AE β a b T) :
    AE (β.snoc A) (ITm.lift a) (ITm.lift b) T := by
  have s : PureTypedSubst pe (Ctx.nil : Ctx Empty (Ty α)) β (β.snoc A) (fun i => (.bv i.succ : ITm Empty Φ (n + 1))) :=
    ⟨fun _ => .bv, fun _ => .bv⟩
  have := h.bsubst s
  simpa only [ITm.lift, rename_eq_bsubst] using this

theorem weaken_underBinder {n : Nat} {β : BoundCtx (Ty α) n} {A X T : Ty α} {a b : ITm Empty Φ (n + 1)}
    (h : AE (β.snoc A) a b T) : AE ((β.snoc X).snoc A) (ITm.underBinder a) (ITm.underBinder b) T := by
  have s : PureTypedSubst pe (Ctx.nil : Ctx Empty (Ty α)) (β.snoc A) ((β.snoc X).snoc A)
      (fun i => (.bv (Fin.cases 0 (fun j => j.succ.succ) i) : ITm Empty Φ (n + 2))) :=
    ⟨fun i => Fin.cases .bv (fun _ => .bv) i, fun i => Fin.cases .bv (fun _ => .bv) i⟩
  have := h.bsubst s
  simpa only [ITm.underBinder, rename_eq_bsubst] using this


theorem plug_hasType_inl {n : Nat} {β : BoundCtx (Ty α) n} {A B T : Ty α} {t : ITm Empty Φ (n + 1)}
    (ht : IHT (β.snoc (.coprod A B)) t T) : IHT (β.snoc A) (plug (fun a => .inl a) t) T :=
  HasType.bsubst (fun i => Fin.cases (.inl .bv) (fun _ => .bv) i) ht

theorem plug_hasType_inr {n : Nat} {β : BoundCtx (Ty α) n} {A B T : Ty α} {t : ITm Empty Φ (n + 1)}
    (ht : IHT (β.snoc (.coprod A B)) t T) : IHT (β.snoc B) (plug (fun a => .inr a) t) T :=
  HasType.bsubst (fun i => Fin.cases (.inr .bv) (fun _ => .bv) i) ht

/-- Split the newest sum variable into its two cases. -/
theorem split_sum {n : Nat} {β : BoundCtx (Ty α) n} {A B T : Ty α} {t : ITm Empty Φ (n + 1)}
    (ht : IHT (β.snoc (.coprod A B)) t T) :
    EQ (β.snoc (.coprod A B)) t
      (.case (.bv 0) (ITm.underBinder (plug (fun a => .inl a) t)) (ITm.underBinder (plug (fun a => .inr a) t))) T := by
  have h1 : EQ (β.snoc (.coprod A B)) (.let₁ (.bv 0) (ITm.underBinder t))
      (ITm.instantiate (ITm.underBinder t) (.bv 0)) T := Equiv.letBeta .bv .bv ht.underBinder
  rw [instantiate_underBinder_bv] at h1
  have hx : IHT (β.snoc (.coprod A B)) (.bv 0) (Silmaril.coprod A B) := .bv
  have h2 : EQ (β.snoc (.coprod A B)) (.let₁ (.bv 0) (ITm.underBinder t))
      (.let₁ (.case (.bv 0) (.inl (.bv 0)) (.inr (.bv 0))) (ITm.underBinder t)) T :=
    .let₁ (Equiv.caseEta hx).symm (.refl ht.underBinder)
  have hl : IHT ((β.snoc (.coprod A B)).snoc A) (.inl (.bv 0)) (Silmaril.coprod A B) := .inl .bv
  have hr : IHT ((β.snoc (.coprod A B)).snoc B) (.inr (.bv 0)) (Silmaril.coprod A B) := .inr .bv
  have h3 := Equiv.bindLetCase (pureEff := pe) hx hl hr (ht.underBinder (X := .coprod A B))
  have h4l := Equiv.letBeta (pureEff := pe) (.inl .bv) hl (ht.underBinder.underBinder (X := A))
  have h4r := Equiv.letBeta (pureEff := pe) (.inr .bv) hr (ht.underBinder.underBinder (X := B))
  rw [instantiate_underBinder_underBinder (fun a => .inl a) (fun _ _ => rfl)] at h4l
  rw [instantiate_underBinder_underBinder (fun a => .inr a) (fun _ _ => rfl)] at h4r
  exact h1.symm.trans (h2.trans (h3.trans (.case (.refl hx) h4l h4r)))

/-- **Open equivalence from all closed instances of an enumeration variable.** -/
theorem abortEquiv_of_instances {A : Ty α} (hA : IsEnum A) : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {T : Ty α}
    {t u : ITm Empty Φ (n + 1)}, IHT (β.snoc A) t T → IHT (β.snoc A) u T →
    (∀ v : LetCase.Structural.Finite.Stop.PureAtom.CVal α Φ A,
      AE β (ITm.instantiate t (Morphism.CaseIter.embed (valTm A v))) (ITm.instantiate u (Morphism.CaseIter.embed (valTm A v))) T) →
    AE (β.snoc A) t u T := by
  induction hA with
  | unit =>
    intro n β T t u ht hu h
    have e1 : EQ (β.snoc .unit) (.let₁ (.bv 0) .unit : ITm Empty Φ (n + 1))
        (ITm.instantiate (.unit : ITm Empty Φ (n + 2)) (.bv 0)) Silmaril.unit :=
      Equiv.letBeta .bv .bv .unit
    have E : EQ (β.snoc .unit) (.bv 0 : ITm Empty Φ (n + 1)) (ITm.lift (.unit : ITm Empty Φ n)) .unit :=
      (Equiv.unitEta .bv).symm.trans e1
    have et := split_var (w := .unit) .unit .unit E ht
    have eu := split_var (w := .unit) .unit .unit E hu
    exact (Refinement.equiv et).trans ((weaken_lift (h ())).trans (Refinement.equiv eu.symm))
  | empty =>
    intro n β T t u ht hu _
    have hz : IHT (β.snoc .empty) (.bv 0) Silmaril.empty := .bv
    have ha : IHT (β.snoc .empty) (.abort (.bv 0)) Silmaril.unit := .abort hz
    have e1 := Equiv.letBeta (pureEff := pe) (.abort .bv) ha (ht.lift (B := Silmaril.unit))
    have e2 := Equiv.letBeta (pureEff := pe) (.abort .bv) ha (hu.lift (B := Silmaril.unit))
    rw [instantiate_lift] at e1 e2
    have e3 := Equiv.emptyInitial (pureEff := pe) hz (ht.lift (B := Silmaril.unit)) (hu.lift (B := Silmaril.unit))
    exact Refinement.equiv (e1.symm.trans (e3.trans e2))
  | @coprod A B hA hB ihA ihB =>
    intro n β T t u ht hu h
    have key := fun (w : ITm Empty Φ (n + 1)) (hw : IHT (β.snoc (.coprod A B)) w T) =>
      split_sum (pe := pe) (A := A) (B := B) hw
    have hl := ihA (β := β) (T := T) (plug_hasType_inl ht) (plug_hasType_inl hu) (fun v => by
      rw [instantiate_plug (fun a => .inl a) (fun _ _ => rfl), instantiate_plug (fun a => .inl a) (fun _ _ => rfl)]
      exact h (.inl v))
    have hr := ihB (β := β) (T := T) (plug_hasType_inr ht) (plug_hasType_inr hu) (fun v => by
      rw [instantiate_plug (fun a => .inr a) (fun _ _ => rfl), instantiate_plug (fun a => .inr a) (fun _ _ => rfl)]
      exact h (.inr v))
    exact (Refinement.equiv (key t ht)).trans ((Refinement.case (Refinement.equiv (.refl .bv))
      (weaken_underBinder hl) (weaken_underBinder hr)).trans (Refinement.equiv (key u hu).symm))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Closed constructor terms are unchanged by substitution. -/
theorem bsubst_valTm {m k : Nat} (σ : Fin m → ITm Empty Φ k) :
    ∀ (A : Ty α) (v : LetCase.Structural.Finite.Stop.PureAtom.CVal α Φ A),
      ITm.bsubst σ (Morphism.CaseIter.embed (valTm (n := m) A v)) = Morphism.CaseIter.embed (valTm (n := k) A v)
  | .unit, _ => rfl
  | .coprod A _, .inl v => by
    simp only [valTm, Morphism.CaseIter.embed, ITm.bsubst]
    rw [bsubst_valTm σ A v]
  | .coprod _ B, .inr v => by
    simp only [valTm, Morphism.CaseIter.embed, ITm.bsubst]
    rw [bsubst_valTm σ B v]
  | .empty, v => (v : PEmpty).elim
  | .base _, _ => rfl
  | .product _ _, _ => rfl

/-- **Open equivalence from all closed valuations of an enumeration context.** -/
theorem abortEquiv_of_valuations : ∀ {n : Nat} (β : BoundCtx (Ty α) n), (∀ i, IsEnum (β.get i)) →
    ∀ {T : Ty α} {t u : ITm Empty Φ n}, IHT β t T → IHT β u T →
    (∀ ρ : (i : Fin n) → LetCase.Structural.Finite.Stop.PureAtom.CVal α Φ (β.get i),
      AE BoundCtx.nil (ITm.bsubst (valSubst β ρ) t) (ITm.bsubst (valSubst β ρ) u) T) →
    AE β t u T
  | 0, .nil, _, T, t, u, _, _, h => by
    have := h (fun i => i.elim0)
    rwa [show valSubst (α := α) (Φ := Φ) BoundCtx.nil (fun i => i.elim0) = ITm.bv from funext fun i => i.elim0,
      ITm.bsubst_id, ITm.bsubst_id] at this
  | n + 1, .snoc β A, hβ, T, t, u, ht, hu, h => by
    refine abortEquiv_of_instances (hβ 0) ht hu fun v => ?_
    have hv : IHT β (Morphism.CaseIter.embed (valTm ((β.snoc A).get 0) v)) A :=
      Morphism.CaseIter.embed_hasType (valD (β := β) ((β.snoc A).get 0) (hβ 0) v).toHasType
    refine abortEquiv_of_valuations β (fun i => hβ i.succ) (ht.instantiate hv) (hu.instantiate hv) fun ρ => ?_
    have key : ∀ s : ITm Empty Φ (n + 1),
        ITm.bsubst (valSubst β ρ) (ITm.instantiate s (Morphism.CaseIter.embed (valTm ((β.snoc A).get 0) v))) =
          ITm.bsubst (valSubst (β.snoc A) (fun i => Fin.cases (motive := fun i =>
            LetCase.Structural.Finite.Stop.PureAtom.CVal α Φ ((β.snoc A).get i)) v ρ i)) s := fun s => by
      simp only [ITm.instantiate, ITm.bsubst_comp]
      refine ITm.bsubst_congr (fun i => ?_) s
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]
        exact bsubst_valTm _ ((β.snoc A).get 0) v
      · rfl
    rw [key, key]
    exact h _

end Typed

end Syntax

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Instances
