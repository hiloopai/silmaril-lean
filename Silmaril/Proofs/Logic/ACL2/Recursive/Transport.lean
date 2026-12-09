module

public import Silmaril.Logic.ACL2.Recursive.Transport.Defs
public import Silmaril.Logic.ACL2.Thms
public import Silmaril.Logic.ACL2.Books.Thms

public section

namespace Silmaril.Proofs.Logic.ACL2.Recursive.Transport

open CategoryTheory Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

variable {S T : Signature} {n : Nat}

/-- Every arrow between two signatures is the same inclusion. -/
theorem hom_eq {A C : Signature} (f g : A ⟶ C) : f = g := by
  cases f; cases g; rfl

theorem toTerm_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) :
    (body : Body S B.members n) →
      (body.mapOld σ).toTerm (B.mapOld σ fresh) = (body.toTerm B).map (B.mapOldHom σ fresh)
  | .base t => by
    change (t.map σ).map _ = (t.map B.inclusion).map _
    rw [← Term.map_comp, ← Term.map_comp, hom_eq (σ ≫ _) (B.inclusion ≫ _)]
  | .call f args => by
    change Term.app _ (fun i => ((args i).map σ).map _) = Term.app _ (fun i => ((args i).map B.inclusion).map _)
    congr 1
    funext i
    rw [← Term.map_comp, ← Term.map_comp, hom_eq (σ ≫ _) (B.inclusion ≫ _)]
  | .apply t args => by
    change ((t.map σ).map _).subst (fun i => Body.toTerm (B.mapOld σ fresh) ((args i).mapOld σ)) =
      ((t.map B.inclusion).subst (fun i => (args i).toTerm B)).map _
    rw [Term.map_subst, ← Term.map_comp, ← Term.map_comp, hom_eq (σ ≫ _) (B.inclusion ≫ _)]
    congr 1
    funext i
    exact toTerm_mapOld B σ fresh (args i)
  | .ite test yes no => by
    change Term.ite ((test.map σ).map _) _ _ = Term.ite ((test.map B.inclusion).map _) _ _
    rw [← Term.map_comp, ← Term.map_comp, hom_eq (σ ≫ _) (B.inclusion ≫ _),
      toTerm_mapOld B σ fresh yes, toTerm_mapOld B σ fresh no]

theorem equation_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) {k : Nat}
    (f : B.members.Symbol k) :
    (B.mapOld σ fresh).equation f = (B.equation f).map (B.mapOldHom σ fresh) := by
  show _ = (definitionEquation (B.symbol f) ((B.body f).toTerm B)).map _
  rw [definitionEquation_map, ← toTerm_mapOld B σ fresh (B.body f)]
  rfl

variable {R : Signature}

theorem callsSatisfy_mapOld (σ : S ⟶ T) (M : Model T) (env : Fin n → M.primitives.Value)
    (p : Call R M.primitives.Value → Prop) :
    (body : Body S R n) → ((body.mapOld σ).CallsSatisfy M env p ↔ body.CallsSatisfy (M.reduct σ) env p)
  | .base _ => Iff.rfl
  | .call f args => by
    change p ⟨_, f, fun i => ((args i).map σ).eval M env⟩ ↔ p ⟨_, f, fun i => (args i).eval (M.reduct σ) env⟩
    simp only [Term.eval_map]
  | .apply _ args => by
    change (∀ i, _) ↔ (∀ i, _)
    exact forall_congr' fun i => callsSatisfy_mapOld σ M env p (args i)
  | .ite test yes no => by
    change ((test.map σ).eval M env ≠ _ → _) ∧ ((test.map σ).eval M env = _ → _) ↔
      (test.eval (M.reduct σ) env ≠ _ → _) ∧ (test.eval (M.reduct σ) env = _ → _)
    rw [Term.eval_map, callsSatisfy_mapOld σ M env p yes, callsSatisfy_mapOld σ M env p no]
    rfl

theorem evalWith_mapOld (σ : S ⟶ T) (M : Model T) (env : Fin n → M.primitives.Value)
    {p : Call R M.primitives.Value → Prop} (recur : ∀ state, p state → M.primitives.Value) :
    (body : Body S R n) → (h : (body.mapOld σ).CallsSatisfy M env p) →
      (body.mapOld σ).evalWith M env recur h =
        body.evalWith (M.reduct σ) env recur ((callsSatisfy_mapOld σ M env p body).mp h)
  | .base t, _ => Term.eval_map σ M env t
  | .call f args, h => by
    change recur ⟨_, f, fun i => ((args i).map σ).eval M env⟩ h =
      recur ⟨_, f, fun i => (args i).eval (M.reduct σ) env⟩ _
    have key : ∀ (a b : Fin _ → M.primitives.Value) (_ : a = b) (ha : p ⟨_, f, a⟩) (hb : p ⟨_, f, b⟩),
        recur ⟨_, f, a⟩ ha = recur ⟨_, f, b⟩ hb := by
      intro a b same ha hb
      subst same
      rfl
    exact key _ _ (funext fun i => Term.eval_map σ M env (args i)) h _
  | .apply t args, h => by
    change (t.map σ).eval M (fun i => ((args i).mapOld σ).evalWith M env recur (h i)) =
      t.eval (M.reduct σ) (fun i => (args i).evalWith (M.reduct σ) env recur _)
    rw [Term.eval_map]
    congr 1
    funext i
    exact evalWith_mapOld σ M env recur (args i) (h i)
  | .ite test yes no, h => by
    have test_eq := Term.eval_map σ M env test
    by_cases hn : test.eval (M.reduct σ) env = (M.reduct σ).primitives.nil
    · have hn' : (test.map σ).eval M env = M.primitives.nil := test_eq.trans hn
      simp only [Body.mapOld, Body.evalWith, hn, hn', ↓reduceDIte]
      exact evalWith_mapOld σ M env recur no _
    · have hn' : ¬ (test.map σ).eval M env = M.primitives.nil := test_eq ▸ hn
      simp only [Body.mapOld, Body.evalWith, hn, hn', ↓reduceDIte]
      exact evalWith_mapOld σ M env recur yes _

theorem terminatesBy_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) (M : Model T)
    (lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop) :
    (B.mapOld σ fresh).TerminatesBy M lt ↔ B.TerminatesBy (M.reduct σ) lt :=
  forall_congr' fun state => callsSatisfy_mapOld σ M state.args _ (B.body state.symbol)

theorem interpretBy_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) (M : Model T)
    {lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : (B.mapOld σ fresh).TerminatesBy M lt) :
    (B.mapOld σ fresh).interpretBy M wf h =
      B.interpretBy (M.reduct σ) wf ((terminatesBy_mapOld B σ fresh M lt).mp h) := by
  unfold Block.interpretBy
  congr 1
  funext state recur
  exact evalWith_mapOld σ M state.args recur (B.body state.symbol) (h state)

theorem modelBy_mapOld_reduct (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) (M : Model T)
    {lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : (B.mapOld σ fresh).TerminatesBy M lt) :
    ((B.mapOld σ fresh).modelBy M wf h).reduct (B.mapOldHom σ fresh) =
      B.modelBy (M.reduct σ) wf ((terminatesBy_mapOld B σ fresh M lt).mp h) := by
  change Model.mk _ _ = Model.mk _ _
  congr 1
  funext k f args
  change (if hm : B.members.arity f.val = some k then (B.mapOld σ fresh).interpretBy M wf h ⟨k, ⟨f.val, hm⟩, args⟩
      else _) = (if hm : B.members.arity f.val = some k then B.interpretBy (M.reduct σ) wf _ ⟨k, ⟨f.val, hm⟩, args⟩
      else _)
  by_cases hm : B.members.arity f.val = some k
  · simp only [hm, ↓reduceDIte, interpretBy_mapOld]
    rfl
  · simp only [hm, ↓reduceDIte]
    rfl

end Silmaril.Proofs.Logic.ACL2.Recursive.Transport
