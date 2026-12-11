module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Methods

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
open Core Elaboration Ordered
variable {w : World} (T : Inputs w) (g : Carriers w.types) (δ : TyEnv 1)
  (cmp : (δ 0).carrier → (δ 0).carrier → Ordering)

theorem singleton (x y : (δ 0).carrier) :
    setCompareBy (finite (δ 0)) cmp (g.pred δ Var (g.encode δ Var {x}))
      (g.pred δ Var (g.encode δ Var {y})) = cmp x y := by
  simp only [setCompareBy, Carriers.encode, Equiv.apply_symm_apply]
  erw [finite_singleton, finite_singleton]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil]

variable {key} (q : Consumer.Checked w key) (f : Selected q) (z : Bool) (D : @Val 1 w.types δ (ord Var))

theorem compatible (on : w.rules.isSome)
    (go : ∀ (c : (δ 0).carrier → (δ 0).carrier → Ordering) (x y : @Val 1 w.types δ Pred),
      (g.elts δ Var x).Finite → (g.elts δ Var y).Finite →
      q.consumer.value δ (fun u v => Lex.labels T (c u v)) x y =
        Lex.labels T (setCompareBy (finite (δ 0)) c (g.pred δ Var x) (g.pred δ Var y))) :
    (∀ (x y : @Val 1 w.types δ Pred), (g.elts δ Var x).Finite → (g.elts δ Var y).Finite →
      w.runtime _ f.sym δ z D x y = Lex.labels T (setCompareBy (finite (δ 0)) cmp (g.pred δ Var x) (g.pred δ Var y))) ↔
      D.1 = fun x y => Lex.labels T (cmp x y) := by
  rw [selected on q f]
  refine ⟨fun h => funext fun x => funext fun y => ?_, fun e => by rw [e]; exact go cmp⟩
  let c := fun x y => (Lex.labels T).symm (D.1 x y)
  have fs (u : (δ 0).carrier) : (g.elts δ Var (g.encode δ Var {u})).Finite := by
    erw [g.elts_encode]; exact Set.finite_singleton _
  have actual := go c _ _ (fs x) (fs y)
  have expect := h _ _ (fs x) (fs y)
  erw [singleton] at actual expect
  have uncode : (fun u v => Lex.labels T (c u v)) = D.1 :=
    funext fun u => funext fun v => (Lex.labels T).apply_symm_apply (D.1 u v)
  erw [uncode, show Lex.labels T (c x y) = D.1 x y from congrFun₂ uncode x y] at actual
  exact actual.symm.trans expect

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
