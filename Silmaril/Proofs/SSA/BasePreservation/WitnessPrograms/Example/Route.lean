module

public import Silmaril.SSA.BasePreservation.WitnessPrograms.Example.Defs

/-! On a collision the empty-heap observation supplies the hidden address.
Prove each branch with the corresponding pure witness. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Example.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg
variable {N : Type} [DecidableEq N] [Infinite N]
local notation "E" => HeapTypicality.effects N
local notation "Δ" => [Addr, Addr, Addr]

theorem test_iff (x b y a : N) (w : Heap N) :
    w ∈ (test N).sat (((((), x), b), y), a) ↔ a = (if y = x then b else y) ∧ w = emp := by
  let γ : (model N).env [Addr, Addr] := (((), x), b)
  change ((y = (model N).val (.var (.s .z)) γ ∧ a = (model N).val (Γ := Δ) (.var (.s .z)) (γ, y)) ∨
    (True ∧ y ≠ (model N).val (.var (.s .z)) γ) ∧ a = (model N).val (Γ := Δ) (.var .z) (γ, y)) ∧ w = emp ↔ _
  simp only [Model.val_var, Model.var, γ]
  by_cases h : y = x <;> simp [h]

theorem functional : ∀ γ, ((test N).fam γ).Functional := by
  rintro ⟨⟨⟨_, x⟩, b⟩, y⟩ _ _ _ _ _ a c _ _ h k
  exact ((test_iff x b y a _).mp h).1.trans ((test_iff x b y c _).mp k).1.symm

theorem inputs (x b : N) (w : Heap N) : w ∈ (input N).sat (((), x), b) ↔ w = emp ∧ b ≠ x := by
  change w = emp ∧ Disjoint (supp (𝔸 := N) b) (supp (𝔸 := N) (((), x) : (model N).env [Addr])) ↔ _
  erw [supp_cons (I := model N) (Γ := []) (A := Addr) () x, Weakening.empty_support, supp_name b, supp_name x]
  simp

theorem admissible (x a : N) (w : Heap N) :
    w ∈ (Visibility.Example.restricted N).at ((), x) a ↔ w = emp ∧ a ≠ x := by
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
  change w ∈ (freshExit ((returnedName N []).substS σ.lift.lift)).sat (((), x), a) ↔ _
  erw [freshExit_iff, supp_cons (I := model N) (Γ := []) (A := Addr) () x, Weakening.empty_support, supp_name x]
  simp only [Finset.empty_union, Finset.mem_singleton, Assn.substS, Assn.map]
  simp only [Model.substEnv_lift (model N)]
  change (∃ y : N, y ≠ x ∧ a = (model N).val (Γ := [Addr]) (.var .z) ((), y) ∧ w = emp) ↔ _
  simp only [Model.val_var, Model.var]
  exact ⟨fun ⟨_, h, e, k⟩ => ⟨k, e.symm ▸ h⟩, fun ⟨k, h⟩ => ⟨a, h, rfl, k⟩⟩

private theorem branch {P : Assn (model N) Δ} {L : LTyR (model N) Δ (.arr Addr)}
    (v : Tm sig .pure Δ Addr)
    (h : ∀ γ w, w ∈ P.sat γ → emp ∈ (test N).sat (γ, (model N).val v γ) ∧ w ∈ L.at γ ((model N).val v γ)) :
    Proven (.reg .tot L (route N) P Fx.none) := by
  cases L with
  | arr _ Q φ =>
    let H := (test N).subst v
    have incl : P.Entails (H.star P) := fun γ w k => ⟨emp, w, (h γ w k).1, k, join_comm (join_emp w)⟩
    refine .subEffectReg (.conseq (.observe (𝓔 := E) (ε := Fx.none) v functional
      (.conseq (.app .stoup (.var .z) (Fx.le_none φ)) ?_)) incl) (Fx.le_none _)
    rintro ⟨γ, a⟩ w ⟨⟨p, u, hp, hu, j⟩, he⟩
    have e : p = emp := hp.2
    subst p
    rw [join_func j (join_comm (join_emp u))]
    change u ∈ Q.sat (γ, (model N).val (Γ := Addr :: Δ) (.var .z) (γ, a))
    change a = (model N).val v γ at he
    rw [Model.val_var, Model.var, he]
    exact (h γ u hu).2

theorem routed : Proven (.reg .tot (Visibility.Example.restricted N).wk.wk (route N) (input N).wk Fx.none) := by
  let H := (input N).wk (A := Addr)
  let C : Assn (model N) Δ := .eqTop (.var (.s .z))
  let L := ((Visibility.Example.restricted N).wk (A := Addr)).wk (A := Addr)
  have chosen (x b y a : N) (w : Heap N) (k : w ∈ (input N).sat (((), x), b))
      (v : a = if y = x then b else y) :
      emp ∈ (test N).sat (((((), x), b), y), a) ∧ w ∈ L.at ((((), x), b), y) a := by
    refine ⟨(test_iff x b y a _).mpr ⟨v, rfl⟩, ?_⟩
    obtain ⟨hw, hb⟩ := (inputs x b w).mp k
    erw [LTyR.at_wk, LTyR.at_wk, admissible]
    refine ⟨hw, ?_⟩
    rw [v]
    split <;> assumption
  have a : Proven (.reg .tot L (route N) (H.and C) Fx.none) := by
    apply branch (.var (.s .z))
    rintro ⟨⟨⟨_, x⟩, b⟩, y⟩ w ⟨k, h⟩
    change y = (model N).val (Γ := [Addr, Addr]) (.var (.s .z)) (((), x), b) at h
    simp only [Model.val_var, Model.var] at h ⊢
    exact chosen x b y b w k (ite_eq_left h).symm
  have b : Proven (.reg .tot L (route N) (CallDomain.except H C) Fx.none) := by
    apply branch (.var .z)
    rintro ⟨⟨⟨_, x⟩, b⟩, y⟩ w ⟨k, h⟩
    change y ≠ (model N).val (Γ := [Addr, Addr]) (.var (.s .z)) (((), x), b) at h
    simp only [Model.val_var, Model.var] at h ⊢
    exact chosen x b y y w k (ite_eq_right h).symm
  exact .conseq (.or a b) (fun γ w k => (em (w ∈ C.sat γ)).imp (And.intro k) (And.intro k))

end SSA.BasePreservation.WitnessPrograms.Example.Proofs
