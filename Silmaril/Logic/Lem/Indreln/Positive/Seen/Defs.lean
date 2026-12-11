module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A positive premise over all naturals

The Num declarations are from reMs Lem 3802cb04, library/num.lem.
See NOTICES/Lem/LICENSE. Pervasives re-exports only Num here.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen

open Core Reconstruction.Expression
open Read.Combined
open scoped Shallow

set_option maxRecDepth 48000

def original := lem_files% ["limit.lem" => "open import Pervasives
indreln [seen : bool -> nat -> bool]
  start : forall. true ==> seen false 0
and next : forall n. seen false n ==> seen false (n + 1)
and limit : forall. (forall n. seen false n) ==> seen true 0
"]

abbrev file := original.val[0]'(by decide +kernel)
def decl := file.decls[1]'(by decide +kernel)

def members := match decl.val with | .relations _ ms _ => ms | _ => []
def rows := match decl.val with | .relations _ _ rs => rs | _ => []
abbrev sig : Signature 0 1 := fun _ => ⟨2, args₂ .bool .nat⟩

def imports := lem_files% ["num.lem" =>
  "class inline ( Numeral 'a ) val fromNumeral : numeral -> 'a end
   class ( NumAdd 'a ) val (+) [`numAdd`] : 'a -> 'a -> 'a end
   val natFromNumeral : numeral -> nat
   instance (Numeral nat) let fromNumeral n = natFromNumeral n end
   val natAdd : nat -> nat -> nat
   instance (NumAdd nat) let (+) = natAdd end",
  "pervasives.lem" => "include import Num"]

abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)

noncomputable def linked :=
  imports.standardWith (target isa) (some Standard.fullPredicates) (by cases isa <;> lem_rfl)
noncomputable abbrev plan := (linked isa).prepared
noncomputable abbrev world := (linked isa).development.world

noncomputable def opened :=
  let s := Elaboration.fileScope (linked isa).development.exports (world isa) file "Limit"
  let d := file.decls[0]'(by decide +kernel)
  Elaboration.action 64 (target isa) s d.span d.val

noncomputable def scope := (Shallow.success (opened isa) (by cases isa <;> lem_rfl)).val.val.1
noncomputable abbrev ns := (scope isa).visible
abbrev r (k : Fin 3) : Surface.Rule := rows.get k

noncomputable abbrev site := finalWorld (linked isa)
noncomputable abbrev X : Forms [] := Guarded.Form (plan isa) (world isa) (ns isa) []
noncomputable abbrev emit : Handler (X isa) (Site.Code (world isa).frag) :=
  Guarded.code (plan isa) (world isa) (ns isa) []
noncomputable abbrev ok : Condition (X isa) (world isa).frag := Guarded.ready (plan isa) (world isa) (ns isa) []
noncomputable abbrev tree (l : List String) (Γ : Ctx 0 l.length) (e : Surface.ExprNode) (a : Ty 0) :=
  Tree (world isa).lookup (ns isa) [] (X isa) l Γ e a

abbrev ls (k : Fin 3) := Source.Positive.names members (r k)
abbrev locals (k : Fin 3) : Ctx 0 (Source.localNames (r k)).length := fun _ => .nat
abbrev ctx (k : Fin 3) := Source.Positive.ctx (ps := []) (ms := members) (r := r k) sig (locals k)
abbrev arity (k : Fin 3) : (r k).args.length = 2 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl

abbrev arg (k : Fin 3) (j : Fin 2) := (r k).args.get (j.cast (arity k).symm)

abbrev plus : Surface.Name :=
  (match (arg 1 1).val with
   | .paren ⟨_, .binop _ op _⟩ => some op
   | _ => none).get (by rfl)

/-- Both lookup and instance selection are checked at the written operator. -/
noncomputable def add :=
  let e : Surface.Expr := ⟨plus.span, .ident ⟨plus, []⟩⟩
  let a : Ty 0 := .arr .nat (.arr .nat .nat)
  let read : Option {u : tree isa (ls 1) (ctx 1) e.val a // u.Meets (emit isa) (ok isa)} := do
    let w := world isa
    let p := plan isa
    let ext := (linked isa).development.files.extension
    let go := Elaboration.synthGroup w (p.hooks.runGroup w ext.rules_eq ext.types_eq) (ns isa) [] 16
    let .ok v := go (ls 1) (ctx 1) (.empty _) e (some a) none | none
    let .ok term := Elaboration.requireType (ps := []) e.span a v | none
    let prop := Guarded.proposer p w (ns isa) [] ext.rules_eq ext.types_eq 16
    let u ← Read.read w (ns isa) _ _ prop.step 16 (ls 1) (ctx 1) e.val term.term
    return ⟨u.tree, u.meets⟩
  read.get (by cases isa <;> lem_rfl)

/-- Select the actual inline Numeral instance under the open rule locals. -/
noncomputable def number (k : Fin 3) (raw : String) (n : Nat) :
    tree isa (ls k) (ctx k) (.lit (.num raw n)) .nat :=
  let lib := At.scalars (plan isa) (site isa)
  let cl := At.context (plan isa) (site isa) (ns isa)
  let z := Classes.Adapter.convert cl (ns isa) lib (Classes.Adapter.dictionaries (ls k) (ctx k)) default 16 n .nat
  let t := (Shallow.success z (by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases isa <;> lem_rfl)).val
  .form (.mk (site isa).rules_eq (site isa).types_eq (.inl (.inr (.number t.val t.property)))) (fun i => i.elim0)

abbrev binder : Surface.Name × Surface.Expr :=
  (match (r 2).premise.val with
   | .paren ⟨_, .quant true [.name x] e⟩ => some (x, e)
   | _ => none).get (by rfl)

abbrev underN : Site [] :=
  Sugar.Source.Meaning.input (("n", .nat) :: Sugar.Adapter.locals (ls 2) (ctx 2)) binder.2 .bool

/-- In the child scope the candidate is at one and the bound natural is at zero. -/
noncomputable def universal : tree isa (ls 2) (ctx 2) (r 2).premise.val .bool :=
  letI := (world isa).types
  letI : @Pattern.Observations (world isa).types := (At.kit (plan isa) (site isa)).observations
  let Q := ((At.kit (plan isa) (site isa)).full?).get (by cases isa <;> lem_rfl)
  let cfg : Sugar.Source.Config (world isa).runtime 0 := At.config (plan isa) (site isa) [] (ns isa)
  let l := Sugar.Adapter.locals (ls 2) (ctx 2)
  let qs := fun _ : Fin 1 => underN
  let test : Sugar.Source.Meaning.Binders qs cfg (("n", .nat) :: l) ["n"] [] (.quant true binder.2) :=
    .test ⟨0, rfl⟩
  let term : Sugar.Source.Meaning.Binders qs cfg l [] [.name binder.1] (.quant true binder.2) :=
    .quant (.name (a := .nat) (.full Q)) (by change ["n"].Nodup; decide) test
  let tag : Sugar.Source.Meaning.Form (ps := []) qs cfg l (.quant true [.name binder.1] binder.2) .bool :=
    .quant (by intro h; cases h) term
  .paren (.form (qs := qs) (.mk (site isa).rules_eq (site isa).types_eq
    (.inr (.inr (.inr tag))))
    (fun _ => .app (a := .nat) (.app (a := .bool)
      (.var (ls := underN.locals) (i := (1 : Fin 2)) rfl rfl) .bool)
      (.var (ls := underN.locals) (i := (0 : Fin 2)) rfl rfl)))

noncomputable def next : tree isa (ls 1) (ctx 1) (arg 1 1).val .nat :=
  .paren (.binop (.app (a := .nat) (.app (a := .nat) (add isa).val
    (.var (ls := ls 1) (i := (0 : Fin 2)) rfl rfl)) (number isa 1 "1" 1)))

noncomputable def call : tree isa (ls 1) (ctx 1) (r 1).premise.val .bool :=
  .app (a := .nat) (.app (a := .bool)
    (.var (ls := ls 1) (i := (1 : Fin 2)) rfl rfl) .bool)
    (.var (ls := ls 1) (i := (0 : Fin 2)) rfl rfl)

noncomputable def premise : (k : Fin 3) → tree isa (ls k) (ctx k) (r k).premise.val .bool :=
  Fin.cases .bool (Fin.cases (call isa) (Fin.cases (universal isa) fun i => i.elim0))

noncomputable def heads : (k : Fin 3) → (j : Fin 2) → tree isa (ls k) (ctx k) (arg k j).val ((sig 0).types j) :=
  Fin.cases (Fin.cases .bool (Fin.cases (number isa 0 "0" 0) fun i => i.elim0))
    (Fin.cases (Fin.cases .bool (Fin.cases (next isa) fun i => i.elim0))
      (Fin.cases (Fin.cases .bool (Fin.cases (number isa 2 "0" 0) fun i => i.elim0)) fun i => i.elim0))

noncomputable abbrev annotations := Elaboration.TypeIn (ns isa) []

noncomputable def rule (k : Fin 3) :
    Source.Positive.RuleTree (world isa) (ns isa) [] members sig (annotations isa) (X isa) (r k) where
  locals := locals k
  distinct := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  annotations i t h := by
    have noTypes : ∀ (j : Fin 3) l, (Source.annotation (r j) l).isNone := by decide +kernel
    rw [Option.isNone_iff_eq_none.mp (noTypes k i)] at h; cases h
  member := (0 : Fin 1)
  target := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  arity := arity k
  premise := premise isa k
  args := heads isa k

noncomputable def group :
    Source.Positive.Group (world isa) (ns isa) [] members rows sig (annotations isa) (X isa) (emit isa) where
  nonempty := by intro e; cases e
  members := by decide +kernel
  labels := by decide +kernel
  rule := rule isa
  covers i := ⟨(0 : Fin 3), (Fin.eq_zero (show Fin 1 from i)).symm⟩

noncomputable abbrev runtime := (world isa).runtime
noncomputable abbrev meaning (δ : TyEnv 0) : Handler (X isa) (@Site.Value [] (world isa).types δ) :=
  Guarded.meaning (plan isa) (world isa) (ns isa) [] δ

abbrev row {T : TypeModel} {δ : TyEnv 0} (b : Bool) (n : Nat) : Args T sig δ 0 :=
  Fin.cons b (Fin.cons n fun i => i.elim0)

noncomputable abbrev step (δ : TyEnv 0) : Relations (world isa).types sig δ → Relations (world isa).types sig δ :=
  letI := (world isa).types
  consequences (runtime isa) δ (group isa).clauses

/-- Iterate the emitted clauses from the empty relation. -/
noncomputable def stage (δ : TyEnv 0) : Nat → Relations (world isa).types sig δ
  | 0 => ⊥
  | k + 1 => step isa δ (stage δ k)

/-- The union of all finite stages, with no closure assumption. -/
noncomputable def atOmega (δ : TyEnv 0) : Relations (world isa).types sig δ :=
  fun i => {xs | ∃ k, xs ∈ stage isa δ k i}

end Silmaril.Logic.Lem.Indreln.Positive.Seen
