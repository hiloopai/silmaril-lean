module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Linked
import Silmaril.Logic.Lem.Development.Targets.Equations.Source.Thms
import Silmaril.Logic.Lem.Development.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A changed import below a strict pattern, on both target selections -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Tests
open Core Elaboration
open Development.Examples.Open (table)
open scoped Shallow
set_option maxRecDepth 48000

private def raw := lem_files% ["test.lem" => "import A
  assert changed : match A.input false with x -> x end"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def p (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) []) (by cases isa <;> lem_rfl)).val

-- The designated input is constant true. A private slot implements identity.
private def hidden (isa : Bool) : World :=
  letI := (p isa).types
  let start := World.start (p isa).rules (p isa).types
  start.batch (fun _ => none) (table false) (fun [_] => table false)

private def w (isa : Bool) : World :=
  letI := (p isa).types
  (hidden isa).batch (F := single Development.Examples.Open.unary)
    (fun k => if k = ["A","input"] then some ⟨_, .fresh⟩ else none) (table true) (fun [_] => table true)
    (symbolEq := Single.symbolEq Development.Examples.Open.unary)

private def reg : Registry := [("A", ⟨.mk ["A"] [("input", ["A","input"])] [], [], []⟩)]
private def attempt (isa : Bool) :=
  buildWith (target isa) reg (w isa) (p isa).hooks 1 raw.val
private def b (isa : Bool) := (attempt isa).toOption.get (by cases isa <;> lem_rfl)
private def claim (isa : Bool) := ((b isa).obligation? ["Test","changed"]).get (by cases isa <;> lem_rfl)
private def read? (isa : Bool) :=
  let q := claim isa
  let same := (b isa).files.extension
  (Guarded.expressions (p isa) 12).expression q.origin
    (q.extension.rules_eq.symm.trans same.rules_eq) (q.extension.types_eq.symm.trans same.types_eq)
    q.scope q.body.params q.body.locals q.body.ctx q.body.matrix q.body.checked.term
private def readback (isa : Bool) := (read? isa).get (by cases isa <;> lem_rfl)

private def redirect (isa keep : Bool) : Hom (w isa).frag (w isa).frag
  | _, .inl c => .inl c
  | _, .inr .fresh => if keep then .inr .fresh else .inl (.inr .fresh)

private theorem atInput (isa : Bool) : (claim isa).origin = w isa := by cases isa <;> lem_rfl

private def ren (isa keep : Bool) : Hom (claim isa).origin.frag (claim isa).origin.frag :=
  (atInput isa).symm ▸ redirect isa keep

private def model (isa keep : Bool) :=
  letI := (claim isa).origin.types
  (claim isa).origin.runtime.reduct (ren isa keep)

-- The client fixes the earlier table but permits either implementation of input.
private def contract (isa : Bool) : Development.Contract (w isa).frag :=
  Development.primitives (F := (hidden isa).frag) (G := single Development.Examples.Open.unary)
    fun M v => M = Development.runtime (hidden isa) ∧ ∃ z, v = @table M.types z

private theorem admitted (isa keep : Bool) :
    ∃ N : (Development.linked (b isa) Development.pinned (contract isa)).Model,
      N.val.reduct (claim isa).extension.hom = ⟨_, model isa keep⟩ := by
  let X := Development.join (Development.runtime (hidden isa)) (table keep)
  have ok : X ∈ (contract isa).admitted := (Development.admitted_primitives _ _ _).mpr ⟨rfl, keep, rfl⟩
  have eq : X = (Development.runtime (w isa)).reduct (redirect isa keep) := by
    apply congrArg (Interpretation.mk (w isa).types)
    funext s c
    rcases c with c | c
    · rfl
    · cases c; cases keep <;> rfl
  have world : (w isa) = (b isa).world := by cases isa <;> lem_rfl
  rw [eq] at ok
  let N : Interpretation (b isa).world.frag := world ▸ (Development.runtime (w isa)).reduct (redirect isa keep)
  have h : (N ∈ (Development.linked (b isa) Development.pinned (contract isa)).contract.admitted) =
      ((Development.runtime (w isa)).reduct (redirect isa keep) ∈ (contract isa).admitted) := by cases isa <;> lem_rfl
  refine ⟨⟨N, h.mpr ok⟩, ?_⟩
  cases isa <;> lem_rfl

section
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
  {X : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

private structure Match (u : Tree get ns ps X ls Γ e a) where
  qs : Fin 2 → Site ps
  tag : X ⟨ls,Γ,e,a⟩ qs
  kids : ∀ i, Tree get ns ps X (qs i).locals (qs i).ctx (qs i).node (qs i).type
  eq : u = .form tag kids

private def top? (u : Tree get ns ps X ls Γ e a) : Option (Match u) :=
  match u with
  | .form (n := 2) tag cs => some ⟨_,tag,cs,rfl⟩
  | _ => none
end

private def top (isa : Bool) := (top? (readback isa).tree).get (by cases isa <;> lem_rfl)
private abbrev emit (isa : Bool) := @Guarded.code _ (p isa) (claim isa).origin (claim isa).scope (claim isa).body.params
private abbrev ready (isa : Bool) := @Guarded.ready _ (p isa) (claim isa).origin (claim isa).scope (claim isa).body.params
private abbrev xs (isa : Bool) (i : Fin 2) := ((top isa).kids i).emit (emit isa)

private def oneRow {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {R : Model F}
    {ps : List String} {n : Nat} {q : Site ps} {qs : Fin n → Site ps} {r : Pattern.Resolver R ps.length}
    (M : Model F) (i : Fin 1) : Pattern.Source.Form r q qs → Prop
  | .input (rows := rs) _ _ A => if h : rs.length = 1 then views M (A.pat (Fin.cast h.symm i)) else False
  | _ => False

private def row {t} {prep : Standard.Prepared t} {v : World} {ns ps q n} {kids : Fin n → Site ps}
    (M : @Model v.types v.frag) (op : Guarded.Form prep v ns ps q kids) (i : Fin 1) : Prop :=
  letI := v.types
  match op.tag with
  | .inr (.inl (.inr (.inl (.inl tag)))) => oneRow M i tag
  | _ => False

private theorem ops (isa keep : Bool) :
    let q := claim isa
    (readback isa).tree.Meets (emit isa)
      (Guarded.laws (p isa) q.origin q.scope q.body.params rfl (model isa keep)) := by
  dsimp only
  rw [(top isa).eq]
  constructor
  · have same : recheck (claim isa).origin.runtime (model isa keep) (emit isa) (ready isa)
        (top isa).tag (xs isa) := by
      refine ⟨ren isa keep, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
      · cases isa <;> cases keep <;> lem_rfl
      · have hit := (readback isa).meets
        rw [(top isa).eq] at hit
        cases isa
        · lem_show (ready false (top false).tag (xs false)); exact hit.1
        · lem_show (ready true (top true).tag (xs true)); exact hit.1
    have agree : Guarded.laws (p isa) _ _ _ rfl (model isa keep) (top isa).tag (xs isa) =
        ((∀ i, row (model isa keep) (top isa).tag i) ∧ recheck (claim isa).origin.runtime (model isa keep)
          (emit isa) (ready isa) (top isa).tag (xs isa)) := by cases isa <;> lem_rfl
    refine agree.mpr ⟨fun i => ?_, same⟩
    rw [Fin.eq_zero i]
    cases isa <;> lem_show True <;> exact trivial
  · intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · cases isa <;> lem_show (True ∧ True) <;> exact ⟨trivial,trivial⟩
    · cases isa <;> lem_show True <;> exact trivial

-- In every assignment the *same read tree* changes value with this slot.
private theorem changed (isa keep : Bool) :
    let q := claim isa
    letI := q.origin.types
    ∀ δ ρ, (readback isa).tree.denote (model isa keep) δ
      (Guarded.meaningAt (p isa) _ _ _ rfl (model isa keep) δ) ρ = keep := by
  intro q δ ρ
  let _ := q.origin.types
  have hd : (model isa keep).reduct q.origin.data = Data.model := by cases isa <;> lem_rfl
  have hl : (model isa keep).reduct q.origin.lists = Lists.model := by cases isa <;> lem_rfl
  rw [← Guarded.eval_model rfl (model isa keep) (readback isa) hd hl (ops isa keep) δ]
  cases isa <;> cases keep <;> lem_rfl

-- The earlier contract may also permit identity when the preferred
-- inline expansion only implements the designated, constant-true input.
private def alternate (isa : Bool) : SavedBody (w isa).runtime (w isa).lookup ["A", "input"] where
  scheme := Development.Examples.Open.unary
  sym := .inr .fresh
  found := rfl
  term := .lam (.bool true)
  agrees _ := rfl

private def here := Surface.Path.mk ⟨default, "input"⟩ []
private def marked : Namespace :=
  let decl : Surface.DeclNode :=
    .value (.inline .all ⟨.function here.root [⟨default, .wild⟩], none, ⟨default, .lit (.bool true)⟩⟩)
  .table ["A"] [("input", ["A","input"])] [] { sources := [(["A","input"], decl)] }

private def pre (isa : Bool) := (w isa).replace ["A","input"] (alternate isa)
private def inserted (isa : Bool) :=
  ((Guarded.expressions (p isa) 4).expression (pre isa) rfl rfl marked []
    [] Fin.elim0 (.ident here) (a := .arr .bool .bool) (.lam (.bool true))).get (by cases isa <;> lem_rfl)

private theorem broken (isa : Bool) :
    letI := (pre isa).types
    let M : Model (pre isa).frag := (pre isa).runtime.reduct (redirect isa false)
    ¬ (inserted isa).tree.Meets (Guarded.code (p isa) _ _ _) (Guarded.laws (p isa) _ _ _ rfl M) := by
  let _ := (pre isa).types
  intro M ok
  have wrong := Guarded.eval_model rfl M (inserted isa) rfl rfl ok Fin.elim0
  have actual : (inserted isa).tree.denote M Fin.elim0
      (Guarded.meaningAt (p isa) (pre isa) marked [] rfl M Fin.elim0) (fun i => i.elim0) false = false := by
    cases isa <;> lem_rfl
  exact Bool.false_ne_true (actual.symm.trans (congrFun (congrFun wrong.symm _) false))

run_cmd do
  for n in [``fixed, ``let_hits, ``runtime_laws, ``meaning_runtime, ``realizes_ready, ``Guarded.realizes_ready,
      ``Guarded.meaning_runtime, ``Guarded.eval_model, ``Guarded.target_model_iff, ``qualified, ``Guarded.qualified,
      ``admitted, ``ops, ``changed, ``broken] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Tests
