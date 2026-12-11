module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Sized.Vectors
import Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Read
import Silmaril.Logic.Lem.Indreln.Source.Sized.Targets
meta import Lean.Util.CollectAxioms

/-! # A length-dependent rule with an input-dependent least predicate -/

namespace Silmaril.Logic.Lem.Indreln.Source.Sized.VectorTests
open scoped Shallow
open Core Reconstruction.Expression
open Numeric.Source.Meaning (Vectors)

private def input := lem_files% ["leading.lem" => "indreln [leading : forall ''n. ''n >= 1 => vector bool ''n -> bool]
  mk : forall v. v.[0] ==> leading v
"]

private def decl := (input.val.head?.get (by lem_rfl)).decls.head?.get (by lem_rfl)

private def parts? : Surface.DeclNode → Option (Surface.Relation × Surface.Rule)
  | .relations _ [m] [r] => some (m, r)
  | _ => none

private def m := ((parts? decl.val).get (by lem_rfl)).1
private def r := ((parts? decl.val).get (by lem_rfl)).2

private abbrev ns := Numeric.Source.initial
private def domain := (Unary.domain? ns m).get (by lem_rfl)

private def signature : Numeric.Source.Signature := ⟨domain.params, domain.ranges, .arr domain.arg .bool⟩

private def argument? : Numeric.FamilyProfile → Option (Numeric.Ty 0 1)
  | ⟨0, 1, _, .arr a .bool⟩ => some a
  | _ => none

private def a := (argument? signature.profile).get (by lem_rfl)
private theorem formed :
    Numeric.Source.SpecifiesIn ns m.scheme ⟨⟨[], ["n"]⟩, [.le (.lit 1) (.var 0)], .arr (.vector .bool (.var 0)) .bool⟩ := by
  have h : Numeric.Source.SpecifiesIn ns m.scheme signature := domain.typed
  have sh : signature = ⟨⟨[], ["n"]⟩, [.le (.lit 1) (.var 0)], .arr a .bool⟩ := by lem_rfl
  have ty : a = .vector .bool (.var 0) := of_decide_eq_true (by lem_rfl)
  rwa [sh, ty] at h

private abbrev header : Headers ns [m] where
  params := ⟨[], ["n"]⟩
  numeric := by simp
  ranges := [.le (.lit 1) (.var 0)]
  args _ := [.vector .bool (.var 0)]
  typed i := by cases Fin.eq_zero i; exact formed
  predicates := by lem_rfl

private def pos (ν : header.Index) : Fin (ν.val 0) :=
  ⟨0, ν.property _ List.mem_cons_self⟩

private def fact? : Surface.ExprNode → Option (Surface.Expr × Surface.Length)
  | .access x i none => some (x, i)
  | _ => none

private def access := (fact? r.premise.val).get (by lem_rfl)
private def path? : Surface.ExprNode → Option Surface.Path
  | .ident x => some x
  | _ => none

private def arg := (path? access.1.val).get (by lem_rfl)
private def result := (path? (r.args.head?.get (by lem_rfl)).val).get (by lem_rfl)

variable (w : Elaboration.World) (ν : header.Index)

private def rule : Source.Positive.RuleTree w ns [] [m] (header.sig ν)
    (header.annotation ν) (Vectors ["n"] ν.val []) r where
  locals _ := Numeric.Vector.vec .bool (ν.val 0)
  distinct := of_decide_eq_true (by lem_rfl)
  annotations i _ h := by cases Fin.eq_zero i; cases h
  member := 0
  target := by lem_rfl
  arity := by lem_rfl
  premise := .form (.index (x := access.1) (first := access.2) (pos ν) ⟨.lit 0, .lit 0, rfl⟩)
    (fun _ => .var (ls := ["v","leading"]) (p := arg) (i := (0 : Fin 2)) rfl (by lem_rfl))
  args j := by
    cases Fin.eq_zero j
    exact .var (ls := ["v","leading"]) (p := result) (i := (0 : Fin 2)) rfl (by lem_rfl)

private abbrev D := Numeric.Vector.types .unit
variable (f : Hom Numeric.Vector.fragment w.frag)

private def sample : Family (vectors .unit) w ns [m] [r] where
  header := header
  populated := ⟨⟨fun _ => 1, by decide⟩⟩
  code _ := Vectors.code f
  ok _ := fun _ _ => True
  group v := {
    nonempty := by simp, members := by simp, labels := by simp
    rule := fun k => by cases Fin.eq_zero k; exact rule w v
    covers := fun i => by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩ }
  meets v k := by
    cases Fin.eq_zero k
    exact ⟨⟨trivial, fun _ => trivial⟩, fun j => by cases Fin.eq_zero j; trivial⟩

variable {w} (M : @Model D w.frag) (δ : TyEnv 0)
  (inc : @Pattern.Includes D _ _ M (Numeric.Vector.model .unit))

private theorem mono : letI := D; (sample w inc.hom).Admitted M := by
  let _ := D
  intro v η
  apply Indreln.Positive.monotone_of
  · intro c hc; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; cases Fin.eq_zero i
    exact fun _ _ _ _ h => h
  · intro c hc; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; cases Fin.eq_zero i
    intro ρ X Y _ _
    apply congrArg (Sigma.mk (0 : Fin 1))
    funext j; cases Fin.eq_zero j; rfl

private theorem projected (x : Fin (ν.val 0) → Bool)
    (data : @Model.reduct D _ _ w.data M = @Data.model D)
    (lists : @Model.reduct D _ _ w.lists M = @Lists.model D) :
    letI := D
    header.observe ((sample w inc.hom).model M (mono M inc)) ν 0 δ x = x (pos ν) := by
  let _ := D
  let g := sample w inc.hom
  have agree : (g.group ν).Agrees M δ (Vectors.value (ps := []) (ν := ν.val) .unit δ) (g.ok ν) :=
    ⟨data, lists, Vectors.realizes (ps := []) (ν := ν.val) inc δ _, g.meets ν⟩
  apply Bool.eq_iff_iff.mpr
  let xs : Args D (header.sig ν) δ 0 := fun j => by cases Fin.eq_zero j; exact x
  refine (g.member M (mono M inc) ν δ _ agree 0 xs).trans ⟨?_, ?_⟩
  · intro hall
    let Y : Relations D (header.sig ν) δ := fun _ => {xs | xs (0 : Fin 1) (pos ν) = true}
    apply hall Y
    intro k ρ on; cases Fin.eq_zero k
    exact on
  · intro hx Y closed
    have claim := closed (0 : Fin 1) (fun _ => x) hx
    have eq : ((g.group ν).rule (0 : Fin 1)).result M δ (Vectors.value (ps := []) (ν := ν.val) .unit δ) Y
        (fun _ => x) = ⟨(0 : Fin 1), xs⟩ := by
      apply congrArg (Sigma.mk (0 : Fin 1))
      funext j; cases Fin.eq_zero j; rfl
    rw [eq] at claim; exact claim

private abbrev cfg (t : Surface.Target) := Numeric.Adapter.rules t .unit
private abbrev start (t : Surface.Target) := Elaboration.World.start (cfg t) D
private def ops (t : Surface.Target) :=
  Numeric.Adapter.operations (w := start t) (Elaboration.Component.refl (cfg t)) rfl rfl

private theorem original : decl.val = .relations .all [m] [r] := by lem_rfl

private theorem targets (t : Surface.Target) (v : HOL4.FromLem.Family.Vocabulary 0) (x : Fin (ν.val 0) → Bool) :
    letI := D
    let u := start t
    let g := sample u (ops t).vec.hom
    let term := Indreln.Positive.Compile.declaration (g.group ν).clauses 0
    let model := Compile.model u.runtime
    HOL4.FromLem.Family.read v term m.name.val model δ x = x (pos ν) ∧
      (ToIsabelle.nativeEquiv D δ _).symm (ToIsabelle.value (ToIsabelle.encodeTable model) term δ) x =
        x (pos ν) := by
  let _ := D
  intro u g term model
  have h := mono u.runtime (ops t).vec
  have expected := projected ν u.runtime δ (ops t).vec x (u.dataLaw rfl) (u.listsLaw rfl)
  have h₁ := g.hol4 u.runtime h ν 0 δ v
  have h₂ := g.isabelle_at u.runtime h ν 0 δ
  constructor
  · exact (congrFun h₁ x).trans expected
  · dsimp only [term, model]
    erw [h₂, Equiv.symm_apply_apply]
    exact expected

run_elab do
  for name in [``vectors_realize, ``original, ``formed, ``mono, ``projected, ``targets] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Sized.VectorTests
