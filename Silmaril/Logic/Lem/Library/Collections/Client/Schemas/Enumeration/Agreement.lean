module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Conversions
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Agreement

/-! # When the selected comparison compares the ordinary ordered lists -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Equations Literals Ordered

variable {w : World} {T : Inputs w} {δ : TyEnv 1}

/-- The two fields are independent in Lem. This relates only the used
fields of this instance, without imposing laws on any other dictionary. -/
structure Coherent (T : Inputs w) (δ : TyEnv 1) (D : @Val 1 w.types δ (ord Var))
    (cmp : (δ 0).carrier → (δ 0).carrier → Ordering) : Prop where
  first : D.1 = fun x y => Lex.labels T (cmp x y)
  third : D.2.2.1 = Ordered.weak cmp

theorem NaturalOrder.coherent {D : Closed w (ord .nat)} (ok : NaturalOrder T D) :
    Coherent T nums (value D) natCmp := by
  refine ⟨ok.compare, ok.le.trans (funext fun x => funext fun y => Bool.eq_iff_iff.mpr ?_)⟩
  exact decide_eq_true_iff.trans Std.isLE_compare.symm

variable {h : Carriers w.types} (u : Conversion h) (z : Bool) (D : @Val 1 w.types δ (ord Var))
    (cmp : (δ 0).carrier → (δ 0).carrier → Ordering)

theorem same_list [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (law : Coherent T δ D cmp) (x : @Val 1 w.types δ Pred) (fin : (h.elts δ Var x).Finite) :
    u.val.value δ z D x = Ordered.finite (δ 0) (Ordered.strict cmp) (h.pred δ Var x) := by
  erw [u.property δ z D x fin (Ordered.weak cmp) law.third inferInstance inferInstance inferInstance, finite_eq _ _ fin]
  exact (Ordered.ordered_eq fin (strict_weak cmp)).symm

variable {key : Key}

section HOL4
variable {p : Standard.Prepared .hol} {arb fs} (b : DevelopmentWith (policy p arb) p.types fs)
    (job : b.files.jobs.any (installs .ordered)) {L : Inputs b.world}
    (a : Lex.Checked L) (q : Consumer.Checked b.world key) (f : Selected q)
    {g : Carriers b.world.types} (o : Conversion g) (dict : @Val 1 b.world.types δ (ord Var))
    (v x : @Val 1 b.world.types δ Pred)

include job a in
/-- Only the two uses of ARB must agree with the finite choice. -/
theorem hol_agreement [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ok : Coherent L δ dict cmp) (fv : (g.elts δ Var v).Finite) (fx : (g.elts δ Var x).Finite)
    (ev : arb (δ 0) (Ordered.strict cmp) (g.pred δ Var v) = finite (δ 0) (Ordered.strict cmp) (g.pred δ Var v))
    (ex : arb (δ 0) (Ordered.strict cmp) (g.pred δ Var x) = finite (δ 0) (Ordered.strict cmp) (g.pred δ Var x)) :
    b.world.runtime _ f.sym δ z dict v x =
      Lex.labels L (List.compareLex cmp (o.val.value δ z dict v) (o.val.value δ z dict x)) := by
  erw [selected (by rw [b.files.extension.rules_eq]; rfl) q f, ok.first, Lex.Checked.hol δ cmp b job a q g,
    setCompareBy, ev, ex, same_list o z dict cmp ok v fv, same_list o z dict cmp ok x fx]

include job a in
/-- On all finite operands, comparison agrees exactly when the selected
comparison field agrees. Singletons give necessity, even for unlawful comparators. -/
theorem hol_compatible_iff (chosen : arb (δ 0) = finite (δ 0)) :
    (∀ (s t : @Val 1 b.world.types δ Pred), (g.elts δ Var s).Finite → (g.elts δ Var t).Finite →
      b.world.runtime _ f.sym δ z dict s t =
        Lex.labels L (setCompareBy (finite (δ 0)) cmp (g.pred δ Var s) (g.pred δ Var t))) ↔
      dict.1 = fun x y => Lex.labels L (cmp x y) := by
  apply Proofs.compatible L g δ cmp q f z dict (by rw [b.files.extension.rules_eq]; rfl)
  intro c s t _ _
  erw [Lex.Checked.hol δ c b job a q g, chosen]

end HOL4

section Isabelle
variable {ss} (b : Standard.Linked .isabelle ss) (job : b.development.files.jobs.any (installs .ordered))
    {L : Inputs b.development.world} (a : Lex.Checked L) (q : Consumer.Checked b.development.world key) (f : Selected q)
    {g : Carriers b.development.world.types} (o : Conversion g) (dict : @Val 1 b.development.world.types δ (ord Var))
    (v x : @Val 1 b.development.world.types δ Pred)

include job a in
theorem isabelle_agreement [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ok : Coherent L δ dict cmp) (fv : (g.elts δ Var v).Finite) (fx : (g.elts δ Var x).Finite) :
    b.development.world.runtime _ f.sym δ z dict v x =
      Lex.labels L (List.compareLex cmp (o.val.value δ z dict v) (o.val.value δ z dict x)) := by
  erw [selected (by rw [b.development.files.extension.rules_eq]; rfl) q f, ok.first,
    Lex.Checked.isabelle δ cmp b job a q g v x fv fx, setCompareBy, same_list o z dict cmp ok v fv, same_list o z dict cmp ok x fx]

include job a in
/-- On all finite operands, comparison agrees exactly when the selected
comparison field agrees. Singletons give necessity, even for unlawful comparators. -/
theorem isabelle_compatible_iff :
    (∀ (s t : @Val 1 b.development.world.types δ Pred), (g.elts δ Var s).Finite → (g.elts δ Var t).Finite →
      b.development.world.runtime _ f.sym δ z dict s t =
        Lex.labels L (setCompareBy (finite (δ 0)) cmp (g.pred δ Var s) (g.pred δ Var t))) ↔
      dict.1 = fun x y => Lex.labels L (cmp x y) := by
  apply Proofs.compatible L g δ cmp q f z dict (by rw [b.development.files.extension.rules_eq]; rfl)
  exact fun c => Lex.Checked.isabelle δ c b job a q g

end Isabelle
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
