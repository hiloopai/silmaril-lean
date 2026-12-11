module

public import Silmaril.Logic.Lem.Directives.Family.Model

public section
namespace Silmaril.Logic.Lem.Directives.Family.Layout.Proofs
open Core
variable {n k : Nat} {D : TypeModel} (l : Layout n k) (δ : TyEnv n) {r : Ty n}
  (make : l.Payload (D := D) δ → Val δ l.carrier)

theorem unique_result (ok : l.Separates δ make) (x : Val δ l.carrier)
    (bs : l.Branches (D := D) δ r) (alt : Default l.exhaustive (Val δ r)) :
    ∃! y, l.Result δ make x bs alt y := by
  by_cases h : x ∈ Set.range make
  · obtain ⟨p, hp⟩ := h
    refine ⟨_, .inl ⟨p, hp, rfl⟩, ?_⟩
    rintro _ (⟨a, ha, rfl⟩ | ⟨_, miss, _⟩)
    · exact congrArg (l.applyBranch δ bs) (ok.1 (ha.trans hp.symm))
    · exact (miss ⟨p, hp⟩).elim
  · have he : l.exhaustive = false := Bool.eq_false_iff.mpr (fun ex => h (ok.2 ex x))
    refine ⟨alt he, .inr ⟨he, h, rfl⟩, ?_⟩
    rintro _ (⟨p, hp, _⟩ | ⟨_, _, rfl⟩)
    · exact (h ⟨p, hp⟩).elim
    · rfl

private theorem injective_of_observations
    (agree : ∀ p q, make p = make q → ∀ bs : l.Branches (D := D) δ .bool,
      l.applyBranch δ bs p = l.applyBranch δ bs q) : Function.Injective make := by
  classical
  intro p q eq
  let bs : l.Branches (D := D) δ .bool := fun i =>
    Curried.curry δ (l.fields i) .bool fun xs => decide (p = ⟨i, xs⟩)
  have picks (a : l.Payload (D := D) δ) : l.applyBranch δ bs a = decide (p = a) :=
    Curried.uncurry_curry ..
  have same := agree p q eq bs
  rw [picks, picks] at same
  exact of_decide_eq_true (same.symm.trans (decide_eq_true rfl))

theorem injective_of_hits (f : Val δ (l.caseType .bool)) (hits : l.OnConstructors δ make f) :
    Function.Injective make := by
  apply injective_of_observations l δ make
  intro p q eq bs
  rw [← hits p bs (fun _ => false), eq]
  exact hits ..

theorem separates_iff :
    l.Separates δ make ↔ ∀ x (bs : l.Branches (D := D) δ .bool) alt, ∃! y, l.Result δ make x bs alt y := by
  classical
  refine ⟨fun ok => unique_result l δ make ok, fun h => ⟨?_, ?_⟩⟩
  · apply injective_of_observations l δ make
    intro p q eq bs
    obtain ⟨_, _, uniq⟩ := h (make q) bs (fun _ => false)
    exact (uniq _ (.inl ⟨p, eq, rfl⟩)).trans (uniq _ (.inl ⟨q, rfl, rfl⟩)).symm
  · intro ex x
    let bs : l.Branches (D := D) δ .bool := fun i => Curried.curry δ (l.fields i) .bool (fun _ => true)
    obtain ⟨_, (⟨a, ha, _⟩ | ⟨no, _⟩), _⟩ := h x bs (fun _ => false)
    · exact ⟨a, ha⟩
    · exact (Bool.false_ne_true (no.symm.trans ex)).elim

theorem computes_iff (ok : l.Separates δ make) (f : Val δ (l.caseType r)) :
    l.Computes δ make f ↔ ∀ x bs alt y, l.Result δ make x bs alt y ↔ l.run δ f x bs alt = y := by
  constructor
  · intro h x bs alt y
    have sound : ∀ z, l.Result δ make x bs alt z → l.run δ f x bs alt = z := by
      rintro _ (⟨p, rfl, rfl⟩ | ⟨no, miss, rfl⟩)
      · exact h.1 p bs alt
      · exact h.2 no x miss bs alt
    obtain ⟨z, hz, _⟩ := unique_result l δ make ok x bs alt
    exact ⟨sound y, fun hy => ((sound _ hz).symm.trans hy) ▸ hz⟩
  · exact fun h => ⟨fun p bs alt => (h ..).mp (.inl ⟨p, rfl, rfl⟩),
      fun no x miss bs alt => (h ..).mp (.inr ⟨no, miss, rfl⟩)⟩

variable {F : Fragment} {d : Nat} {Γ : Ctx n d}

private theorem eval_finish (M : Model F) (ρ : Env δ Γ) (ex : Bool)
    (t : Term F Γ (finish ex r)) (alt : Default ex (Term F Γ r)) :
    (finishTerm ex t alt).eval M δ ρ = finishValue δ ex (t.eval M δ ρ) (fun h => (alt h).eval M δ ρ) := by
  cases ex <;> rfl

theorem eval_openCall (M : Model F) (ρ : Env δ Γ) (op : Term F Γ (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) :
    (l.openCall op x bs alt).eval M δ ρ =
      l.run δ (op.eval M δ ρ) (x.eval M δ ρ) (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) := by
  erw [openCall, eval_finish, Term.eval_apps, Term.eval]
  rfl

theorem eval_call (M : Model F) (ρ : Env δ Γ) (op : Pattern.Closed F (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) :
    (l.call op x bs alt).eval M δ ρ =
      l.run δ (op.value M δ) (x.eval M δ ρ) (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) := by
  erw [call, eval_openCall, Indreln.Binders.eval_rename]
  have empty : Indreln.Binders.Ren.pull (Γ := Fin.elim0) (fun i => i.elim0) ρ = (fun i => i.elim0) :=
    funext fun i => i.elim0
  erw [empty]
  rfl

end Silmaril.Logic.Lem.Directives.Family.Layout.Proofs
