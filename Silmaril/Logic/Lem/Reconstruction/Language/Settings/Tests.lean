module

import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Thms
import Silmaril.Logic.Lem.Reconstruction.Language.Scopes

/-! # A live representation with an impossible equation -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Tests
open Core Elaboration Directives.Linker

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def k := ["Demo", "f"]
private def sig : Signature := ⟨[], .arr .bool .bool⟩
private def token : TypeCtor := ⟨["Demo"], "token", 0, 0⟩
private def g : Store := {values := [(k, sig.scheme), (["Demo", "X"], ⟨0, .named token Fin.elim0 Fin.elim0⟩)]}
private def s : Scope := {
  path := ["Demo"]
  visible := .table ["Demo"] [("f", k), ("X", ["Demo", "X"])] [] {constructors := [["Demo", "X"]]}
}
private def xs := [(path "X").root]
private def src : Surface.Expr := ⟨default, .ident (path "X")⟩
private def d : Surface.Decl := ⟨default, .directive (.termRep .hol .function (path "f") xs (.replacement src))⟩
private def j : Field.Input 0 := ⟨["X"], Ctx.push Fin.elim0 .bool, .bool⟩
private def plan : Plan d := single [] j true

private def opening : Opening s.visible [] src.val (.start sig.result) (Field.template xs src).val j :=
  .lam (by decide) ⟨(path "X").root, none, rfl, rfl, by simp⟩ .here

private def rule : Rule .hol g s d (annotateKey k) g plan :=
  .template sig j
    (.replacement rfl (.value (.here _) rfl rfl) (by decide) rfl)
    rfl ⟨by decide, by decide⟩ opening (.replace (.plain rfl))

private def trees : plan.Trees g s :=
  let b : Expression.Tree g.lookup s.visible [] (forms g s.visible [] [] true) ["X"] j.ctx src.val .bool :=
    @Expression.Tree.var _ g.lookup s.visible [] (forms g s.visible [] [] true) ["X"] j.ctx (path "X") 0 rfl rfl
  Fin.cases (fun _ => b) (fun i => i.elim0)

example : s.visible.constructorAt ["X"] = some ["Demo", "X"] := rfl
example : ¬ Variable g s.visible [] "X" :=
  Variable.nullary (k := ["Demo", "X"]) (n := 0) (c := token) (ws := Fin.elim0) (ts := Fin.elim0) (by decide) rfl rfl

example : plan.Judges g s := Plan.judges_iff.mpr ⟨Fin.cases (fun i => ⟨trees (0 : Fin 1) i, trivial⟩) (fun i => i.elim0)⟩

variable {D : TypeModel} (I : Interpretation D) (J : Inputs D) (A : Valuation D g)

private theorem equation :
    rule.Means I A.plain A.plain A.qualified A.qualified (plan.denote trees J A) ↔
      A.plain sig.scheme ⟨k, rfl⟩ = fun _ (b : Bool) => b := by rfl

/-- Suppose the preceding definition returns false on true. Changing
the external inputs cannot repair this otherwise well-typed override. -/
example (old : A.plain sig.scheme ⟨k, rfl⟩ Fin.elim0 true = false) :
    ¬rule.Means I A.plain A.plain A.qualified A.qualified (plan.denote trees J A) := by
  intro ok
  have h := congrFun (congrFun ((equation I J A).mp ok) Fin.elim0) true
  exact Bool.noConfusion (old.symm.trans h)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Tests
