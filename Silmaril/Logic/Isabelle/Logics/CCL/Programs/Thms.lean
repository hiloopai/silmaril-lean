module

public import Silmaril.Logic.Isabelle.Logics.CCL.Programs.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Programs.Congruence

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

variable {s t u : Term} {v w : Value}

theorem Eval.deterministic (h : Eval t v) (k : Eval t w) : v = w :=
  Proofs.Logic.Isabelle.Logics.CCL.deterministic h k

theorem Value.eval (v : Value) : Eval v.term v :=
  Proofs.Logic.Isabelle.Logics.CCL.value_eval v

theorem bot_diverges : Diverges Term.bot := Proofs.Logic.Isabelle.Logics.CCL.bot_diverges

theorem Below.unfold (h : Below s t) : Forward Below s t :=
  Proofs.Logic.Isabelle.Logics.CCL.unfold_po h

theorem Below.fold (h : Forward Below s t) : Below s t :=
  Proofs.Logic.Isabelle.Logics.CCL.fold_po h

theorem Below.refl (t : Term) : Below t t := Proofs.Logic.Isabelle.Logics.CCL.refl t

theorem Below.trans (a : Below s t) (b : Below t u) : Below s u :=
  Proofs.Logic.Isabelle.Logics.CCL.trans a b

theorem Below.minimal (t : Term) : Below Term.bot t :=
  .fold fun v h => (bot_diverges v h).elim

theorem values_below (m : Matches Below v w) : Below v.term w.term :=
  Proofs.Logic.Isabelle.Logics.CCL.values_below m

/-- Compatibility with all three inputs, including captured values under lambdas. -/
theorem compatible (b : Body) {c c' x x' y y' : Term}
    (hc : Below c c') (hx : Below x x') (hy : Below y y') :
    Below (b.run c x y) (b.run c' x' y') :=
  Proofs.Logic.Isabelle.Logics.CCL.compatible b hc hx hy

theorem eq_iff : Equiv s t ↔ Below s t ∧ Below t s :=
  Proofs.Logic.Isabelle.Logics.CCL.eq_iff

theorem Equiv.refl (t : Term) : Equiv t t := eq_iff.mpr ⟨.refl t, .refl t⟩
theorem Equiv.symm (h : Equiv s t) : Equiv t s := eq_iff.mpr (eq_iff.mp h).symm
theorem Equiv.trans (a : Equiv s t) (b : Equiv t u) : Equiv s u :=
  eq_iff.mpr ⟨(eq_iff.mp a).1.trans (eq_iff.mp b).1, (eq_iff.mp b).2.trans (eq_iff.mp a).2⟩

theorem Equiv.unfold (h : Equiv s t) : Forward Equiv s t :=
  Proofs.Logic.Isabelle.Logics.CCL.forward_mono (fun _ _ => eq_iff.mpr)
    (Proofs.Logic.Isabelle.Logics.CCL.both (eq_iff.mp h).1 (eq_iff.mp h).2)

theorem Equiv.of_eval (h : ∀ v, Eval s v ↔ Eval t v) : Equiv s t :=
  Proofs.Logic.Isabelle.Logics.CCL.equiv_of_eval h

theorem Eval.equiv (h : Eval s v) : Equiv s v.term :=
  .of_eval fun _ => ⟨fun k => h.deterministic k ▸ v.eval, fun k => v.eval.deterministic k ▸ h⟩

theorem eq_bot_iff : Equiv t Term.bot ↔ Diverges t :=
  Proofs.Logic.Isabelle.Logics.CCL.eq_bot_iff

theorem Value.not_bot (v : Value) : ¬ Equiv v.term Term.bot := fun h => eq_bot_iff.mp h v v.eval

theorem app_beta (b : Body) (e x : Term) : Equiv (.app (.lam b e) x) (b.call e x) :=
  Proofs.Logic.Isabelle.Logics.CCL.app_beta b e x

theorem case_beta (v : Value) (d e : Term) (p l : Body) (c : Term) :
    Equiv (.cases v.term d e p l c) (v.select d e p l c) :=
  Proofs.Logic.Isabelle.Logics.CCL.case_beta v d e p l c

theorem case_bot (d e : Term) (p l : Body) (c : Term) :
    Equiv (.cases .bot d e p l c) .bot :=
  eq_bot_iff.mpr fun _ h => by cases h with | cases f _ => exact bot_diverges _ f

theorem fix_unfold (b : Body) (e : Term) : Equiv (.fix b e) (b.call e (.fix b e)) :=
  app_beta (.subst b .env (.app .x .x) (.app .x .x)) e _

/-- Self-application computes the least pre-fixed point of an executable context. -/
theorem fix_le (b : Body) (e u : Term) (h : Below (b.call e u) u) : Below (.fix b e) u :=
  Proofs.Logic.Isabelle.Logics.CCL.fix_le b e u h

theorem Matches.mono {R S : Term → Term → Prop} (h : ∀ x y, R x y → S x y)
    (m : Matches R v w) : Matches S v w :=
  Proofs.Logic.Isabelle.Logics.CCL.matches_mono h m

theorem Matches.compose {R S T : Term → Term → Prop} {z : Value}
    (h : ∀ x y z, R x y → S y z → T x z)
    (a : Matches R v w) (b : Matches S w z) : Matches T v z :=
  Proofs.Logic.Isabelle.Logics.CCL.compose h a b

theorem Equiv.values (h : Equiv v.term w.term) : Matches Equiv v w := by
  obtain ⟨w', k, m⟩ := h.unfold v v.eval
  exact k.deterministic w.eval ▸ m

theorem cases_compatible (d e : Term) (p l : Body) {c c' : Term}
    (hx : Below s t) (hc : Below c c') :
    Below (.cases s d e p l c) (.cases t d e p l c') :=
  Proofs.Logic.Isabelle.Logics.CCL.cases_compatible d e p l hx hc

theorem apply_iff (f x : Term) : Eval (.app f x) v ↔ Eval (f.applyDef x) v :=
  Proofs.Logic.Isabelle.Logics.CCL.apply_iff f x

end Silmaril.Logic.Isabelle.Logics.CCL
