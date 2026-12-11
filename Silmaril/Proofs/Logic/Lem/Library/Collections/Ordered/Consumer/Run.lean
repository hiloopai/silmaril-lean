module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Thms

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Proofs
open Core Elaboration

variable {w : World} {key : Key} (q : Checked w key) (δ : TyEnv 1)
variable (c : (δ 0).carrier → (δ 0).carrier → Label w) (s t : @Val 1 w.types δ (set elem))

private theorem ev_id {a : Ty 1} {d} {Γ : Ctx 1 d} (y : w.frag.Const ⟨1,a⟩) (ρ : @Env _ _ w.types δ Γ) :
    @Term.eval 1 w.types _ w.runtime δ _ _ _ (Lists.Inline.Literal.ident a y) ρ = w.runtime _ y δ := by
  let _ := w.types
  exact eq_of_heq (Ref.eval_term (Ref.mk ⟨1,a⟩ y Ty.param) a.subst_id w.runtime δ ρ)

private theorem ev_equal (on : w.rules.isSome) {n d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ) :
    @Term.eval n w.types _ w.runtime δ _ _ _ (equal q.toInputs) ρ =
    (q.eqDict.value (fun _ => ⟨Bool, false⟩)).1 := by
  let _ := w.types
  unfold equal
  simp only [Term.eval]
  erw [Term.eval_map, w.dataLaw on]
  rfl

private theorem ev_tag {d} {Γ : Ctx 1 d} (ρ : @Env _ _ w.types δ Γ) :
    let tag : Ref w.frag 1 := ⟨_, q.lt.sym, fun _ => .bool⟩
    @Term.eval 1 w.types _ w.runtime δ _ _ _ (tag.term (a := result) rfl) ρ = lt q.toInputs := rfl

public theorem run (on : w.rules.isSome) : q.consumer.value δ c s t =
    q.lex.value δ c (q.convert.value δ (q.less δ c) s) (q.convert.value δ (q.less δ c) t) := by
  let _ := w.types
  rw [← q.agrees]
  simp only [template, Term.value, Term.eval, Lists.Inline.Check.Symbol.value, ev_id]
  erw [ev_id]
  simp only [ev_tag]
  let start : Env δ (Fin.elim0 : Ctx 1 0) := fun i => i.elim0
  let ρ := ((start.push (a := comparison) c).push (a := set elem) s).push (a := set elem) t
  have eq : (fun x y => (equal q.toInputs).eval w.runtime δ ((ρ.push (a := elem) x).push (a := elem) y)
      (c x y) (lt q.toInputs)) = q.less δ c := by
    funext x y
    exact congrFun (congrFun ((ev_equal q on δ _).trans (ev_equal q on Fin.elim0 _).symm) (c x y)) (lt q.toInputs)
  exact congrArg (fun p => q.lex.value δ c (q.convert.value δ p s) (q.convert.value δ p t)) eq

private theorem named {v : Op.ordered.Value w.types} (law : Realized .ordered v w.frame) :
    q.convert.value δ = v δ := by
  obtain ⟨_, c, found, eq⟩ := law
  have hc : q.convert.sym = c :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (q.convert.found.symm.trans found))).2
  cases hc
  exact eq δ

public theorem chosen {D : TypeModel} (hd : w.types = D) (h : Carriers w.types) (b : Carriers D)
    (arb : Arbitrary) (law : Realized .ordered (value b arb) w.frame) :
    q.convert.value δ = value h arb δ := by
  cases hd
  exact named q δ law

public theorem sorted {D : TypeModel} (hd : w.types = D) (h : Carriers w.types) (b : Carriers D)
    (law : ∃ off, Realized .ordered (b.ordered off) w.frame)
    (p : (δ 0).carrier → (δ 0).carrier → Bool)
    (s : @Val 1 w.types δ (set elem)) (fin : (h.elts δ elem s).Finite) :
    q.convert.value δ p s = Sets.ordered fin p := by
  cases hd
  obtain ⟨off, law⟩ := law
  exact (congrFun (congrFun (named q δ law) p) s).trans (dite_eq_left fin)

end Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Proofs
