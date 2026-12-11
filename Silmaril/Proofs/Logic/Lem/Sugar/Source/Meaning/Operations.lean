module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Operations
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Value

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
open Core Pattern

variable {T : TypeModel} {F : Fragment} {M N : Model F} {n d : Nat} {Γ : Ctx n d}
  {a b : Ty n} {L : Library M} {δ : TyEnv n} {xs ys : List (Operation F n)}

theorem parts (h : Agree N M δ (xs ++ ys)) : Agree N M δ xs ∧ Agree N M δ ys :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun y hy => h y (List.mem_append_right _ hy)⟩

theorem rest {x} (h : Agree N M δ (x :: xs)) : Agree N M δ xs := fun y hy => h y (.tail x hy)

theorem firstOp {t : Term F Γ a} (h : Agree N M δ (operation t :: xs)) :
    t.eval N δ = t.eval M δ := h _ (.head _)

variable (H : LibraryAt L N)

@[expose] def library : Library N := ⟨⟨L.data.hom, H.1⟩, ⟨L.lists.hom, H.2⟩⟩

variable (δ : TyEnv n) (ρ : Env δ Γ)

include H

theorem branchIn (p : Term F Γ .bool) (yes no : Term F Γ b) :
    (branch L.data p yes no).eval N δ ρ =
      if (show Bool from p.eval N δ ρ) then yes.eval N δ ρ else no.eval N δ ρ :=
  eval_branch (library H) δ ρ p yes no

theorem literalIn (ts : List (Term F Γ a)) :
    (L.literal a ts).eval N δ ρ = ts.map (fun t => t.eval N δ ρ) := by
  have eq : L.literal a ts = (library H).literal a ts := by
    induction ts <;> simp only [Library.literal, *] <;> rfl
  rw [eq, eval_literal]

theorem concatMapIn (xs : Term F Γ (.list a)) (k : Term F Γ (.arr a (.list b))) :
    (L.concatMap xs k).eval N δ ρ = List.flatMap (k.eval N δ ρ) (xs.eval N δ ρ) :=
  eval_concatMap (library H) δ ρ xs k

theorem setIn (Q : EqualityAt M a) (ts : List (Term F Γ a))
    (ok : Agree N M δ (equalityOp L Γ Q :: xs)) (y : Val δ a) :
    (L.setLiteral Q ts).eval N δ ρ y = true ↔ y ∈ ts.map (fun t => t.eval N δ ρ) := by
  let k : Term F Γ (.arr a (setTy a)) := .lam (L.singleton Q (.var 0))
  have hit (x : Val δ a) : k.eval N δ ρ x y = true ↔ x = y := by
    change (L.singleton Q (.var 0)).eval N δ (ρ.push x) y = true ↔ _
    rw [firstOp ok]
    exact eval_singleton L δ (ρ.push x) Q (.var 0) y
  change ((Domain.list (L.literal a ts)).union (library H) k).eval N δ ρ y = true ↔ _
  simp only [eval_union, Domain.mem, literalIn H, hit, exists_eq_right]

variable [O : @Observations T] {l : Locals n}

omit H in
private theorem feedIn (p : Pat M a) (t : Term F (p.scope l).ctx b) (γ : Env δ l.ctx)
    (x : Val δ a) {σ : Env δ (p.scope l).ctx} (h : p.Matches δ x l γ σ)
    (ok : Agree N M δ (feedOp Γ p b :: xs)) :
    (p.feed (.var 0) (.var 1)).eval N δ ((ρ.push ((p.close l t).eval N δ γ)).push x) = t.eval N δ σ := by
  rw [firstOp ok]
  exact apply_closure δ ((ρ.push ((p.close l t).eval N δ γ)).push x) p (.var 0) (.var 1) t γ σ h rfl

omit H in
theorem totalIn (p : Pat M a) (t : Term F (p.scope l).ctx b) (γ : Env δ l.ctx)
    (x : Val δ a) {σ : Env δ (p.scope l).ctx} (h : p.Matches δ x l γ σ)
    (ok : Agree N M δ (feedOp l.ctx p b :: xs)) :
    (L.matching p t none).eval N δ γ x = t.eval N δ σ :=
  feedIn δ γ p t γ x h ok

theorem partialIn {ps : List String} {a b : Ty ps.length} {l : Locals ps.length} (δ : TyEnv ps.length)
    (p : Pat M a) (t : Term F (p.scope l).ctx b) (miss : Term F l.ctx b)
    (γ : Env δ l.ctx) (ok : Agree N M δ (matchOps L l.ctx p b)) :
    (L.matching p t (some miss)).eval N δ γ =
      fun x => onMatch δ p γ x (t.eval N δ) (miss.eval N δ γ) := by
  funext x
  let η := ((γ.push (miss.eval N δ γ)).push ((p.close l t).eval N δ γ)).push x
  change (branch L.data (p.test L.data (.var 0)) (p.feed (.var 0) (.var 1)) (.var 2)).eval N δ η = _
  rw [branchIn H, firstOp ok]
  have hit : (p.test L.data (.var 0)).eval M δ η = true ↔ ∃ σ, p.Matches δ x l γ σ :=
    p.test_iff L.data δ (.var 0) η γ
  unfold onMatch
  split
  · rw [dite_eq_left (hit.mp ‹_›)]
    exact feedIn δ (γ.push (miss.eval N δ γ)) p t γ x (hit.mp ‹_›).choose_spec (rest ok)
  · rw [dite_eq_right (mt hit.mpr ‹_›)]
    rfl

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Proofs
