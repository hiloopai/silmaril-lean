module

import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Thms

/-! # Length-indexed constructor with a hidden class argument -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families.Tests
open Core Elaboration

private def path (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private def xs := [Surface.Param.length (path "n").root]
private def profile := Datatype.Source.profile xs
private def key := ["M", "Z"]
private def ns : Namespace := .table ["M"] [("Z", key)] [] {
  types := [("t", profile.head ["M"] "t")]
  typeBindings := [("t", profile.nominal ["M"] "t")]
}

private def carrier : (Numeric.Source.partition xs).Ty := (profile.nominal ["M"] "t").body
private def sig : Numeric.Source.Signature := ⟨_, [], carrier⟩
private def q : Numeric.Class.Qualified := ⟨sig, [.length ["M", "C"] ⟨0, by decide⟩ .bool]⟩
private def g : Store := {numeric := [.signature key q]}

private theorem formed : Numeric.Source.TypeIn ns (Numeric.Source.partition xs)
    (.app (path "t") (typeArgs xs)) carrier :=
  .binding (entry := profile.nominal ["M"] "t") rfl
    (.size rfl (.var ⟨0, by decide⟩) .nil) ⟨rfl, rfl, rfl⟩ fun _ =>
    congrArg₂ (Ty.named _) (funext (Fin.cases rfl fun i => i.elim0)) (funext fun i => i.elim0)

private def member (ν : Numeric.Assignment 1) {n} (σ : Fin 0 → Ty n) :
    Member g key ((carrier.erase ν).subst σ) where
  op := .qualified (.family key q rfl ν (fun _ h => nomatch h) σ) rfl (.inr rfl)
  fields := []
  arity := rfl
  determined := fun i => i.elim0
  typed := rfl

private def registration : Registration g ns true (path "t") xs [path "Z"] none where
  key := ["M", "t"]
  address := .ty (c := profile.head ["M"] "t") rfl
  unique := by decide
  carrier
  formed
  keys := fun _ => key
  named := Fin.cases (.value (.here _) rfl rfl) (fun i => i.elim0)
  distinct := by decide
  members := fun ν _ σ _ => member ν σ
  caseKey := fun _ h => nomatch h
  cases := fun _ h => nomatch h

example (ν : Numeric.Assignment 1) : (registration.atTypes ν (Ty.param (n := 0))).count 0 = 0 := rfl

example {D : TypeModel} (δ : TyEnv 0) (ν : Numeric.Assignment 1) (dict : Bool) :
    (member ν Ty.param).op.Args (D := D) δ := Fin.cases dict fun i => i.elim0

private def d : Surface.Decl :=
  ⟨default, .directive (.patternMatch .all true (path "t") xs [path "Z"] none)⟩

example : Rule .hol g {path := ["M"], visible := ns} d {} g (Plan.empty d rfl) :=
  .header (.familyAt rfl registration) rfl

/-- Retaining only the positive widths cannot supply the declared family,
even if each constructor instance may choose a different substitution. -/
example : ¬(∀ ν : Numeric.Assignment 1, ∃ μ : Numeric.Assignment 1, Numeric.Satisfies [.le (.lit 1) (.var 0)] μ ∧
    carrier.erase μ = carrier.erase ν) := by
  rintro all; obtain ⟨μ, ok, eq⟩ := all (fun _ => 0)
  have zero : μ 0 = 0 := congrFun (eq_of_heq (Ty.named.inj eq).2.1) (0 : Fin 1)
  exact Nat.not_succ_le_zero 0 ((show 1 ≤ μ 0 from ok _ (.head [])).trans zero.le)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families.Tests
