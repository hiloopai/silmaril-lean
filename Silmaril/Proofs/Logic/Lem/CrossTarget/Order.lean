module

public import Silmaril.Logic.Lem.CrossTarget.Order.Defs
import Silmaril.Logic.Lem.Indreln.Binders.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Order.Proofs
open Core Classes Indreln.Binders

variable {q p : Qualified} (a : Alignment q p) {n d : Nat} (σ : Fin p.plain.arity → Ty n)
variable {T : TypeModel} {F : Fragment} {Γ : Ctx n d} (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ)

private theorem retype {u v : Ty n} (e : u = v) (t : Term F Γ u) :
    (e ▸ t : Term F Γ v).eval M δ ρ = e ▸ t.eval M δ ρ := by cases e; rfl

public theorem arguments (V : Ty n → Type) (xs : ∀ j, V (p.domains σ j)) (i) :
    a.arguments σ V xs i = (a.domain σ i).symm ▸ xs (a.slots i) := by
  change cast _ (xs (a.slots i)) = _
  exact eq_of_heq ((cast_heq _ _).trans (eqRec_heq _ _).symm)

public theorem call (c : F.Const q.lower) (xs : ∀ j, Term F Γ (p.domains σ j)) :
    (a.call σ c xs).eval M δ ρ =
      a.result σ ▸ q.invoke M δ c (σ ∘ a.params) (a.arguments σ (Val δ) fun j => (xs j).eval M δ ρ) := by
  rw [Alignment.call, retype, Qualified.eval_invoke]
  have h : (fun i => (a.arguments σ (Term F Γ) xs i).eval M δ ρ) =
      a.arguments σ (Val δ) (fun j => (xs j).eval M δ ρ) := by
    funext i
    rw [arguments, retype, arguments]
  rw [h]

public theorem wrapper (c : F.Const q.lower) (δ : TyEnv p.plain.arity) (ds : Env δ (p.domains Ty.param)) :
    Curried.uncurry δ (p.domains Ty.param) p.plain.body ((a.wrapper c).value M δ) ds =
      a.body ▸ q.invoke M δ c (Ty.param ∘ a.params) (a.arguments Ty.param (Val δ) ds) := by
  let ts := p.domains Ty.param
  let ρ : Env δ (Fin.elim0 : Ctx _ 0) := fun i => i.elim0
  have h : (fun j => ((inner Fin.elim0 ts).var j).eval M δ (extend ρ ds)) = ds := by
    funext j
    exact (eval_rename M δ (.var j) (inner Fin.elim0 ts) (extend ρ ds)).trans (congrFun (pull_inner δ ρ ds) j)
  unfold Alignment.wrapper
  erw [Term.value, eval_abstractArgs, retype, call, h]
  exact eq_of_heq ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))

public theorem all_slots (V : Ty n → Type) (P : (g : Goal n) → V g.dict → Prop)
    (xs : ∀ j, V (p.domains σ j)) :
    (∀ i, P (q.goals (σ ∘ a.params) i) (a.arguments σ V xs i)) ↔
    (∀ j, P (p.goals σ j) (xs j)) := by
  have transport {g g' : Goal n} (e : g = g') (x : V g'.dict) :
      P g ((congrArg Goal.dict e).symm ▸ x) ↔ P g' x := by cases e; rfl
  have h (i) : P (q.goals (σ ∘ a.params) i) (a.arguments σ V xs i) ↔
      P (p.goals σ (a.slots i)) (xs (a.slots i)) := by
    rw [arguments]
    exact transport (a.goal σ i) _
  constructor
  · intro hs j
    obtain ⟨i, rfl⟩ := a.slots.surjective j
    exact (h i).mp (hs i)
  · exact fun hs i => (h i).mpr (hs _)

public theorem denotes (c : F.Const q.lower) (rs : List (Entry F)) (given : Values T δ)
    (v : Val δ (q.plain.body.subst (σ ∘ a.params))) :
    Denotes M rs δ given (.global ⟨q.plain, Symbol.qualified q c, σ ∘ a.params⟩) ρ v ↔
      ∃ ds : Env δ (p.domains σ), (∀ j, ∃ t : Evidence F (p.goals σ j),
          Selected rs t ∧ t.interpret M δ given = some (ds j)) ∧
        v = q.invoke M δ c (σ ∘ a.params) (a.arguments σ (Val δ) ds) := by
  let P := fun (g : Goal n) (x : Val δ g.dict) =>
    ∃ t : Evidence F g, Selected rs t ∧ t.interpret M δ given = some x
  change (∃ ds, (∀ i, P (q.goals (σ ∘ a.params) i) (ds i)) ∧ v = q.invoke M δ c _ ds) ↔ _
  constructor
  · rintro ⟨xs, ht, hv⟩
    obtain ⟨ys, rfl⟩ := (a.arguments σ (Val δ)).surjective xs
    exact ⟨ys, (all_slots a σ _ P ys).mp ht, hv⟩
  · rintro ⟨ys, ht, hv⟩
    exact ⟨_, (all_slots a σ _ P ys).mpr ht, hv⟩

end Silmaril.Logic.Lem.CrossTarget.Order.Proofs
