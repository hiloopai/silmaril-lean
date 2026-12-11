module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms
import Silmaril.Logic.Lem.Reconstruction.Language.Files
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Rigid list modes at every vector width -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.SizeTests
open Core Elaboration Indreln.Source.Adapter
open scoped Shallow
noncomputable section

private def input := lem_files% ["probe.lem" =>
"indreln [R : forall ''n. vector bool ''n -> vector bool ''n -> bool; solve : input -> output -> list]
Step : forall x. true ==> R x x
"]

private abbrev file := input.val[0]'(by decide)
private abbrev decl := file.decls[0]'(by decide)
private abbrev ms := match decl.val with | .relations _ ms _ => ms | _ => []
private abbrev rs := match decl.val with | .relations _ _ rs => rs | _ => []
private abbrev selection (t : Surface.Target) : Selection := ⟨t, some {
  types := [Numeric.vectorHead, Numeric.bitHead],
  typeBindings := [("vector", Numeric.Source.vectorProfile.nominal [] "vector")] }⟩
private abbrev s := (selection .hol).scope [] file "Probe"
private abbrev V : Numeric.Ty 0 1 := .vector .bool (.var 0)
private abbrev headers : Sized [] 1 where
  names := ["n"]
  numeric := by decide
  ranges := []
  populated := ⟨fun _ => 0, fun _ h => nomatch h⟩
  body _ := .arr V (.arr V .bool)
  needs _ := []
  order := ⟨0, fun _ => Equiv.refl _, fun _ j => j.elim0⟩

private abbrev vec (n : Nat) : Ty 0 := Numeric.Vector.vec .bool n
private abbrev sig (n : Nat) : Indreln.Signature 0 1 := fun _ => ⟨2, fun _ => vec n⟩

private def group : Relations {} s ms rs where
  nonempty := by decide
  distinct := by decide
  labels := by decide
  params := []
  rigid := .nil
  header := .sized headers
  fresh _ := ⟨rfl, rfl, rfl, rfl⟩
  fits i bad := by cases Fin.eq_zero i; contradiction
  typed i := by
    cases Fin.eq_zero i
    let ty := (ms.get (0 : Fin 1)).scheme
    let q := (Numeric.Source.signatureIn s.visible 32 ty).toOption.get (by lem_rfl)
    have e : q.val = (headers.spec 0).plain := by lem_rfl
    exact ⟨e ▸ q.property, .nil, .nil⟩
  sig ν := sig (ν.val (0 : Fin 1))
  predicate _ _ := rfl
  rule ν k := by
    cases Fin.eq_zero k
    exact ⟨fun _ => vec (ν.val (0 : Fin 1)), by decide, fun i _ h => by cases Fin.eq_zero i; contradiction,
      (0 : Fin 1), rfl, rfl⟩
  covers _ i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩

private abbrev plan : Plan decl := group.plan (sp := decl.span) (ts := .all)
private def trees : plan.Terms {} s := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
  all_goals intro _
  · exact ⟨.bool, trivial⟩
  · exact ⟨.var (ls := ["x", "R"]) (i := (0 : Fin 2)) rfl rfl, trivial⟩
  · exact ⟨.var (ls := ["x", "R"]) (i := (0 : Fin 2)) rfl rfl, trivial⟩

private abbrev D := Layouts.types [] (Numeric.Vector.types .unit)
private abbrev w := World.start (policy .hol) D
private def before := (Symbols.empty w).read w.runtime
private abbrev point (n : Nat) : Assignment group D :=
  ⟨⟨fun _ => n, fun _ h => nomatch h⟩, Fin.elim0, fun i => i.elim0⟩

private abbrev name (x : String) : Surface.Path := ⟨⟨default, x⟩, []⟩
private abbrev bool : Surface.Ty := ⟨default, .app (name "bool") []⟩
private abbrev arg (n : Nat) : Surface.Ty :=
  ⟨default, .app (name "vector") [bool, ⟨default, .length ⟨default, .const n⟩⟩]⟩
private abbrev bs (n : Nat) : List Surface.Relation :=
  [{ms.get (0 : Fin 1) with scheme := ⟨none, ⟨default, .arrow (arg n) ⟨default, .arrow (arg n) bool⟩⟩⟩}]

private theorem formed (n : Nat) : TypeIn s.visible [] (arg n).val (vec n) := by
  let e := Numeric.Source.vectorProfile.nominal [] "vector"
  let args : List (Datatype.Source.Arg (rigidProfile [])) := [.ty .bool, .length (.lit n)]
  have ok : Datatype.Source.Arg.Fits args e.params := ⟨rfl, rfl, rfl⟩
  have law : TypeIn s.visible [] (arg n).val (bindingType e args ok) :=
    .binding (e := e) (args := args) rfl (.ty (a := .bool) (.bool rfl) (.size rfl (.lit n) .nil)) ok
  have eq : bindingType e args ok = vec n := by
    unfold bindingType
    simp [args, e, Datatype.Source.Profile.nominal, Numeric.Ty.erase, Ty.specialize, Ty.subst,
      mappedArgs_eq, Numeric.Vector.vec, vec]
    refine ⟨rfl, heq_of_eq ?_, heq_of_eq ?_⟩
    all_goals funext i; cases Fin.eq_zero i; rfl
  exact eq ▸ law

private theorem rigidVar {F : Fragment} {k d} (Γ : Ctx k d) (i : Fin d) :
    Inference.Unambiguous (F := F) Γ (.var i) (Γ i) := by
  have inv {a} (t : Term F Γ a) (h : Inference.forget t.erase = .var i) :
      HEq t (Term.var (F := F) (Γ := Γ) i) := by cases t <;> cases h; rfl
  exact fun t u e f => eq_of_heq ((inv t e).trans (inv u f).symm)

private theorem rigidBool {F : Fragment} {k d} (Γ : Ctx k d) :
    Inference.Unambiguous (F := F) Γ (.bool true) .bool := by
  have inv {a} (t : Term F Γ a) (h : Inference.forget t.erase = .bool true) :
      HEq t (Term.bool (F := F) (Γ := Γ) true) := by cases t <;> cases h; rfl
  exact fun t u e f => eq_of_heq ((inv t e).trans (inv u f).symm)

private abbrev localTy (n : Nat) : Ctx 0 1 := fun _ => vec n
private def block (n : Nat) : Linked w s (bs n) rs where
  ps := []
  rigid := .nil
  sig := sig n
  headers i := by
    cases Fin.eq_zero i
    exact ⟨rfl, .arr (formed n) (.arr (formed n) (.bool rfl))⟩
  clauses _ := ⟨"Step", ⟨1, localTy n⟩, .test (.bool true), ⟨(0 : Fin 1), fun _ => .var (0 : Fin 1)⟩⟩
  links k := by
    cases Fin.eq_zero k
    refine .mk (c := Indreln.Source.context (environment s) w s (bs n) [] (sig n))
      (r := rs.get (0 : Fin 1)) (localTy n) (by unfold Indreln.Source.LocalScope; exact of_decide_eq_true (by lem_rfl))
      (fun i _ h => by cases Fin.eq_zero i; contradiction) ?_ ⟨rfl, rfl, ?_⟩
    · exact .test ⟨.bool, .bool, .inl ⟨.bool, .bool, .bool, rigidBool _⟩⟩
    · refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
      all_goals
        exact ⟨.ident (by change "x" ∉ ["R"]; decide), .var rfl rfl,
          .inl ⟨.ident (by change "x" ∉ ["R"]; decide), .localVar rfl rfl, .var rfl rfl, rigidVar _ (0 : Fin 1)⟩⟩
  wf := by unfold Indreln.WellFormed; exact of_decide_eq_true (by lem_rfl)
  fresh := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact of_decide_eq_true (by lem_rfl)
    · exact of_decide_eq_true (by lem_rfl)
    · exact of_decide_eq_true (by lem_rfl)
    · exact fun _ => ⟨List.not_mem_nil, List.not_mem_nil, List.not_mem_nil, rfl⟩
    · exact of_decide_eq_true (by lem_rfl)
    · exact .nil
    · exact fun _ h => nomatch h
  deps := by unfold Indreln.Source.Dependencies; exact of_decide_eq_true (by lem_rfl)
  request i j := by
    cases Fin.eq_zero i
    cases Fin.eq_zero j
    exact (Indreln.Source.readMode none 2 ((ms.get (0 : Fin 1)).functions.get (0 : Fin 1)).2).toOption.get (by lem_rfl)

private theorem specialized (n : Nat) : Specializes group (point n).width (block n) where
  requests := rfl
  generated := by lem_rfl
  layout := by
    unfold context finite
    congr 1; funext k; cases Fin.eq_zero k; rfl
  target k := by cases Fin.eq_zero k; rfl
  fresh _ := ⟨rfl, rfl, rfl, rfl⟩
  profile := .inl ⟨rfl, fun i j => by cases Fin.eq_zero i; cases Fin.eq_zero j; exact ⟨by lem_rfl, by lem_rfl⟩⟩

private def prog (n) :=
  (Polymorphic.compile (block n) ⟨Indreln.Compile.quantifierModel, rfl⟩
    (Layouts.realize [] (Numeric.Vector.types .unit)) decl.span).toOption.get (by lem_rfl)

private def value := Plan.denote (fun i ν => (trees i ν).val) (.unused D) before

private theorem saved (n : Nat) (i : Fin 3) :
    group.value value (point n).width (locate decl.span .all ms rs i) = value i (point n).width :=
  read_at (locate decl.span .all ms rs) (fun x => (group.site x (point n).width).Value (D := D)) _ i

private theorem agrees (n : Nat) : Presents value (point n) (specialized n) w.runtime := by
  intro k
  cases Fin.eq_zero k
  apply heq_of_eq
  funext Y ρ
  apply Prod.ext
  · have e := saved n 0
    change group.value value (point n).width ⟨(0 : Fin 1), none⟩ = _ at e
    unfold original Enabled
    erw [e]
    rfl
  · have localEq : group.env (point n).width (point n).types (point n).dictionaries Y (0 : Fin 1) ρ
        (0 : Fin 2) = ρ (0 : Fin 1) := by
      let l := Pattern.Linker.locals ["x", "R"] (Indreln.Binders.under (Indreln.predicateTypes (sig n)) (localTy n))
      have hh {Γ Δ : Ctx 0 2} (e : (⟨2, Γ⟩ : Pattern.Linker.Telescope 0) = ⟨2, Δ⟩) (xs : @Env _ _ D Fin.elim0 Γ) :
          HEq ((cast (congrArg (fun q : Pattern.Linker.Telescope 0 => @Env _ _ D Fin.elim0 q.2) e) xs) (0 : Fin 2))
            (xs 0) := by cases eq_of_heq (Sigma.mk.inj e).2; rfl
      exact eq_of_heq (hh l.property.types.symm (Indreln.Binders.extend (Indreln.characteristic Y) ρ))
    change group.result value (point n).width (point n).types (point n).dictionaries Y (0 : Fin 1) ρ =
      (⟨(0 : Fin 1), fun _ => ρ (0 : Fin 1)⟩ : Indreln.Fact D (sig n) Fin.elim0)
    unfold result
    congr 1
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) j
    · have e := saved n 1
      change group.value value (point n).width ⟨(0 : Fin 1), some (0 : Fin 2)⟩ = _ at e
      erw [e]; exact localEq
    · have e := saved n 2
      change group.value value (point n).width ⟨(0 : Fin 1), some (1 : Fin 2)⟩ = _ at e
      erw [e]; exact localEq

private def checked (t : Surface.Target) (on : selected t .all = true) (n : Nat) :
    Rigid.Binding t trees (.unused D) before (point n) (block n) :=
  ⟨on, specialized n, agrees n, fun _ => .leaf rfl, prog n, of_decide_eq_true (by lem_rfl), by lem_rfl⟩

theorem typed (n : Nat) :
    Typed .hol group (point n).width (block n) decl.span .all ∧
    Typed .isabelle group (point n).width (block n) decl.span .all :=
  ⟨(checked .hol rfl n).typed, (checked .isabelle rfl n).typed⟩

private abbrev solve (n : Nat) : Indreln.Source.Adapter.Item (block n) := .fn (0 : Fin 1) (0 : Fin 1)

theorem different_width (n m : Nat) (bad : n ≠ m) (ns site p) : ¬ Use (point n) (solve n) (point m) ns site p :=
  fun read => bad (congrArg (fun a : Assignment group D => a.width.val (0 : Fin 1)) read.same.symm)

/-- A fixed witness layout cannot store this rule variable at every width. -/
theorem fields_vary (v : group.header.Index) :
    ¬ (∀ ν k, (group.rule ν k).locals = (group.rule v k).locals) := by
  intro same
  have eq := (same (point 0).width (0 : Fin 1)).trans (same (point 1).width (0 : Fin 1)).symm
  exact (show vec 0 ≠ vec 1 by decide +kernel) (congrFun eq (0 : Fin 1))

private def answer (n : Nat) : (Fin n → Bool) → List (Fin n → Bool) :=
  cast (by lem_rfl) ((prog n).runtime _ (.extra (specialized n).generated (solve n)) Fin.elim0)

open Indreln.Generation

theorem singleton (n : Nat) (x : Fin n → Bool) : answer n x = [x] := by
  let k : Slot (block n).block := (0 : Fin 1)
  let i := (clause (block n).block k).head.rel
  let j : Indreln.Source.Functions (bs n) i := (0 : Fin 1)
  let m := (block n).mode i j
  let ys : @Env _ _ D (point n).types (Positions.types m true) := fun _ => x
  let ρ : @Env _ _ D (point n).types (clause (block n).block k).locals.types := fun _ => x
  have ok : Applicable w.runtime (clause (block n).block k)
      (m.inputs (Positions.expand m true ys)) ρ := by
    refine ⟨⟨by lem_rfl, by lem_show (true = true); rfl⟩, funext ?_⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) <;> lem_rfl
  have h := list_leaf (block n) ((prog n).carriers (specialized n).generated) w.runtime
    (point n).types k j (by lem_rfl) (by lem_rfl) (by lem_rfl)
    (of_decide_eq_true (by lem_rfl)) ((prog n).ready i j).1
    ((checked .isabelle rfl n).means.2.2 (solve n)) ys ρ ok
  exact Eq.mp (by lem_rfl) h

run_cmd do
  for n in [``typed, ``checked, ``singleton, ``different_width, ``fields_vary] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.SizeTests
