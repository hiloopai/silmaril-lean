module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
import Silmaril.Logic.Lem.Reconstruction.Language.Meaning
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # A typed recursive file with no total interpretation -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Tests
open Core
open scoped Shallow

private def input := lem_files% ["loop.lem" =>
"let rec f _ = if f false then false else true
"]

private abbrev file := input.val[0]'(by decide)
private abbrev decl := file.decls[0]'(by decide)
private abbrev bs := match decl.val with | .value (.recursive _ xs) => xs | _ => []
private abbrev clause := bs[0]'(by decide)
private abbrev arg := match clause.head with
  | .function _ (p :: _) => p
  | _ => ⟨default, .wild⟩

private abbrev selection : Selection := ⟨.hol, some {}⟩
private abbrev scope := selection.scope [] file "Loop"
private abbrev pub : Elaboration.Publication := {values := ["f"]}

private def rows : Rows bs where
  names := ["f"]
  names_eq := by lem_rfl
  nonempty := by decide
  count _ := 0
  arms _ := [(arg, clause.body)]
  pos := {
    toFun := fun _ => (0 : Fin 1)
    invFun := fun _ => ⟨0, 0⟩
    left_inv := fun ⟨i, j⟩ => by cases Fin.eq_zero i; cases Fin.eq_zero j; rfl
    right_inv := fun i => (Fin.eq_zero i).symm }
  order _ := by intro i j h; cases Fin.eq_zero i; cases Fin.eq_zero j; exact (lt_irrefl _ h).elim
  original i j := by
    cases Fin.eq_zero i
    cases Fin.eq_zero j
    exact ⟨_, arg, [], rfl, rfl, rfl, rfl⟩

private def group : Recursive {} scope bs where
  rows := rows
  params := []
  rigid := .nil
  header := .plain (Ctx.push Fin.elim0 (.arr .bool .bool))
  fresh _ := ⟨rfl, rfl, rfl, rfl⟩
  fits _ := ⟨rfl, fun _ h => nomatch h⟩
  inputs _ _ _ := .bool
  result _ _ := .bool
  arrow _ i := by cases Fin.eq_zero i; rfl
  patterns _ _ := {
    bound := fun _ => []
    pat := fun j => by cases Fin.eq_zero j; exact .wild
    arities := (Pattern.TupleArity.consistent_iff _).mp (by lem_rfl)
    nonempty := by decide +revert +kernel }
  annotation _ _ _ _ h := nomatch h

private abbrev plan : Plan decl := group.plan (ts := .all) (sp := decl.span)

private def rule : Rule .hol {} scope decl {values := ["f"]}
    (group.header.publish {} scope rows.names.get) plan :=
  .recursive group (by decide)

private def trees : plan.Trees {} scope := fun i _ => by
  cases Fin.eq_zero i
  exact .ite (.app (.var (ls := ["f"]) (i := (0 : Fin 1)) rfl rfl) .bool) .bool .bool

private abbrev store := group.header.publish {} scope rows.names.get

private def installed : Installed .hol {} scope decl pub store where
  plan := plan
  header := .groups rule
  terms := fun i j => ⟨trees i j, by cases Fin.eq_zero i; exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩

private abbrev outline : Outline :=
  ⟨"Loop", scope.install pub decl.val, [.install scope decl pub]⟩

private def checked : FileTree selection [] {} file outline store where
  boundary := ⟨by lem_rfl, rfl, by decide +kernel⟩
  block := .step (xs := [.install scope decl pub]) decl
    (.install rfl (by lem_rfl) rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
    (.install (by lem_rfl) rfl) (.done (.done (by lem_rfl) (by lem_rfl) (by lem_rfl)))
  trace := .cons (.install installed) (.nil _)

theorem typed : FileTyped selection [] {} file outline store := fileTyped_iff.mpr ⟨checked⟩
example : checked.erase = file := checked.erase_eq
example : Installs .hol {} scope decl pub store := installs_iff.mpr ⟨installed⟩

-- A declaration of f at a different domain blocks this proposed group.
private abbrev wrong : Elaboration.Scope :=
  {scope with pending := [("f", ⟨[], .arr .nat .bool⟩)]}

theorem wrong_domain : ¬ group.header.Promised {} wrong rows.names.get (0 : Fin 1) := by
  intro h
  have eq := h.2 ([], ⟨⟨0, .arr .nat .bool⟩, []⟩) rfl
  contradiction

variable {D : TypeModel} (I : Inputs D) (old : Valuation D {})
  (out : Valuation D (group.header.publish {} scope rows.names.get))

private theorem impossible : ¬ rule.Means (fun δ => (I.ops δ).patterns)
    old.plain out.plain old.qualified out.qualified (Plan.denote trees I old) := by
  intro h
  obtain ⟨v, _, eq⟩ := h () Fin.elim0
  obtain ⟨j, ρ, hit, body⟩ := eq (fun i => i.elim0) (0 : Fin 1) (fun _ => false)
  cases Fin.eq_zero j
  have same := Option.some.inj hit.1
  subst ρ
  let b : Bool := v (0 : Fin 1) false
  change (if b then false else true) = b at body
  cases test : b <;> simp [test] at body

/-- The parsed and typed file has no model for any basis or
interpretation of the input or output store. -/
theorem no_model (basis : Basis D) (ls : Statements) : ¬ checked.Models basis old out ls := by
  rintro ⟨middle, _, law, _⟩
  exact impossible basis.inputs old middle law.2

run_cmd do
  for n in [``typed, ``checked, ``wrong_domain, ``no_model, ``Rule.means_of_realized,
      ``Destructure.iff_hits, ``Recursive.emit_agrees, ``Recursive.Decisions.targets_iff,
      ``Relations.emit_agrees, ``Relations.Code.targets, ``Relations.Exports.of_interprets] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Tests
