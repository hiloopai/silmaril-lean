module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Indreln.Source.Sized.Standard
import Silmaril.Logic.Lem.Indreln.Source.Sized.Read
import Silmaril.Logic.Lem.Indreln.Source.Sized.Targets
import Silmaril.Logic.Lem.Numeric.Shallow.Defs
import Silmaril.Logic.Lem.Shallow.Sized.History.Thms
meta import Lean.Util.CollectAxioms

/-! # Literal named files on both selections -/

namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Tests
open scoped Shallow
open Reconstruction

private def pass := lem_files% ["accept.lem" => "indreln [accept : forall ''n. vector bool ''n -> bool]
  mk : forall v. true ==> accept v
"]

private def fail := lem_files% ["accept.lem" => "indreln [accept : forall ''n. vector bool ''n -> bool]
  mk : forall v. false ==> accept v
"]

private def suite {ss} (f : Shallow.Parsed ss) : Σ ss, Shallow.Parsed ss := ⟨ss, f⟩

private def sources : Bool → Σ ss, Shallow.Parsed ss
  | true => suite pass
  | false => suite fail

private def imports := lem_files% ["client.lem" => "import Accept
module R = Accept
"]

private def files (e : Bool) := (sources e).2.append imports

variable (e : Bool) (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

private def prep := (Standard.prepare t (files e).val).toOption.get
  (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)
private def dialect := ordinary (prep e t ht).types
private def config := rules (prep e t ht) (dialect e t ht)
private noncomputable def opts := over (prep e t ht) (dialect e t ht) Unary.supply

private theorem ok :
    (Elaboration.linkFilesWith (config e t ht) (prep e t ht).types (opts e t ht) (files e).val).toOption.isSome := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private noncomputable def linked := (files e).link (config e t ht) (prep e t ht).types (opts e t ht) (ok e t ht)

private theorem source :
    Elaboration.linkSourcesWith _ _ (opts e t ht) _ = .ok (linked e t ht) :=
  (files e).link_ok _

private def read := reader (owns_standard (prep e t ht) (dialect e t ht))
private theorem covered : ((read e t ht).files? (linked e t ht).development.files rfl).isSome := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private def Certified {D : Core.TypeModel} (L : Dialect D) {r : Elaboration.Rules} {fs}
    (b : Elaboration.DevelopmentWith r D fs) : Prop :=
  Nonempty (Development.adapted b).Model ∧
    (∃ x : Whole.BatchTree _ r.target fs (eraseBuild b), x.Matches (alignment L r.target)) ∧
    Standard.Denotation.Whole.Justified (alignment L r.target) (meaning L r.target) b Development.pinned

private theorem forLink {D : Core.TypeModel} {L : Dialect D} {r : Elaboration.Rules} {fs}
    (own : Owns L r) (b : Elaboration.DevelopmentWith r D fs)
    (success : ((reader own).files? b.files rfl).isSome) :
    Certified L b :=
  let all := (((reader own).files? b.files rfl).get success).down
  ⟨⟨Development.adaptedModel b⟩, (reader own).covers b rfl success,
    Standard.Denotation.Whole.aligned (b := b) all (fun _ h => h)⟩

private theorem matched : Certified (dialect e t ht) (linked e t ht).development :=
  forLink (owns_standard (prep e t ht) (dialect e t ht)) (linked e t ht).development (covered e t ht)

private def file := (files e).val.head?.get (by cases e <;> lem_rfl)
private def decl := (file e).decls.head?.get (by cases e <;> lem_rfl)
private def parts? : Surface.DeclNode → Option (Surface.Relation × Surface.Rule)
  | .relations _ [m] [r] => some (m, r)
  | _ => none
private def parts := (parts? (decl e).val).get (by cases e <;> lem_rfl)

private def previous := Elaboration.World.start (config e t ht) (prep e t ht).types
private def scope := Elaboration.fileScope [] (previous e t ht) (file e) "Accept"
private def dom := (Unary.domain? (scope e t ht).visible (parts e).1).get
  (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)
private def row := ((Unary.row? (parts e).1 (parts e).2).get (by cases e <;> lem_rfl)).val

private def wanted : Numeric.FamilyProfile := ⟨0, 1, [], .arr (.vector .bool (.var 0)) .bool⟩

private def profile := ((dom e t ht).header.family 0).profile

private theorem profile_ok : profile e t ht = wanted := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private noncomputable def publicValue :=
  (Shallow.family? (linked e t ht).development ["Client", "R", "accept"] (profile e t ht)).get
    (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)

private theorem parameters : (dom e t ht).params = ⟨[], ["n"]⟩ := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private theorem guard : (row e).test = e := by cases e <;> lem_rfl

section Values
variable (v : (dom e t ht).header.Index) (δ : Core.TyEnv (dom e t ht).params.types.length)

private def observe {m ns cfg D fs} (u : Unary.Domain ns m) (b : Elaboration.DevelopmentWith cfg D fs)
    (f : Shallow.FamilyValue b ["Client", "R", "accept"] (u.header.family 0).profile)
    (ν : u.header.Index) (η : Core.TyEnv u.params.types.length) :
    @Core.Val _ D η (predicateTypes (u.header.sig ν) 0) :=
  b.world.runtimeAt b.files.extension.types_eq _ (f.family.symbol ν.val ν.property) η

private noncomputable def observed := observe (dom e t ht) (linked e t ht).development (publicValue e t ht) v δ

private noncomputable def generated {m ns} (u : Unary.Domain ns m) (r : Unary.Row m)
    (w : Elaboration.World) (v : u.header.Index) (δ : Core.TyEnv u.params.types.length) :=
  letI := w.types
  u.header.observe ((Unary.family w u r w.types).definitions.model (Compile.model w.runtime)) v 0 δ

private theorem generated_eq {m ns} (u : Unary.Domain ns m) (r : Unary.Row m)
    (w : Elaboration.World) (v : u.header.Index) (δ : Core.TyEnv u.params.types.length) :
    generated u r w v δ = fun _ => r.test := by
  unfold generated
  erw [(Unary.family w u r w.types).compiled _ (Unary.admitted w.runtime u r w.types)]
  exact Unary.value w.runtime u r w.types v δ

private noncomputable def body {m ns} (u : Unary.Domain ns m) (r : Unary.Row m)
    (cfg : Elaboration.Rules) (D : Core.TypeModel) (v : u.header.Index) (δ : Core.TyEnv u.params.types.length) :
    @Core.Val _ D δ (predicateTypes (u.header.sig v) 0) :=
  generated u r (Elaboration.World.start cfg D) v δ

private theorem body_eq {m ns} (u : Unary.Domain ns m) (r : Unary.Row m)
    (cfg : Elaboration.Rules) (D : Core.TypeModel) (v : u.header.Index) (δ : Core.TyEnv u.params.types.length) :
    body u r cfg D v δ = fun _ => r.test := generated_eq u r _ v δ

private def Equation := ∀ v δ, observed e t ht v δ = body (dom e t ht) (row e) (config e t ht) (prep e t ht).types v δ

private theorem equation : Equation e t ht := by
  rcases ht with rfl | rfl <;> cases e <;> intro ν η <;> lem_rfl

/-- Changing just the written guard reverses the result at every input. -/
private theorem exactValue : observed e t ht v δ = fun _ => e := by
  have eq := body_eq (dom e t ht) (row e) (config e t ht) (prep e t ht).types v δ
  rw [guard] at eq
  exact (equation e t ht v δ).trans eq

/-- The numeric slot is retained at every length, including zero. -/
private theorem all_lengths (n : Nat) : Numeric.Satisfies (dom e t ht).ranges (fun _ => n) := by
  have h : (dom e t ht).ranges = [] := by rcases ht with rfl | rfl <;> cases e <;> lem_rfl
  simp [h, Numeric.Satisfies]

end Values

private def law := lem_files% ["law.lem" => "import Client
lemma linked : forall v. Client.R.accept (v : vector bool ''n)
"]

open Shallow.Sized.History in
private noncomputable def supplement {t : Surface.Target} (p : Standard.Prepared t) : Policy p :=
  let L := ordinary p.types
  .component p (Elaboration.Component.right (a := policy L t) (b := p.rules) rfl) (over p L Unary.supply)

private noncomputable def history :=
  (Shallow.success (Shallow.Sized.History.link ((files e).append law) t (usingPolicy := supplement))
    (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)).val

private noncomputable def q := ((history e t ht).lookup ["Law", "linked"]).get
  (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)

private def width (n : Nat) : (dom e t ht).header.Index := ⟨fun _ => n, all_lengths e t ht n⟩
private def env : Core.TyEnv (dom e t ht).params.types.length :=
  fun i => (i.cast (congrArg (fun ps : Numeric.Source.Params => ps.types.length) (parameters e t ht))).elim0

private abbrev Input (n : Nat) := @Core.Val _ (prep e t ht).types (env e t ht)
  ((dom e t ht).arg.erase (width e t ht n).val)

private def Statement := ∀ (n : Nat) (_ : Core.TyEnv 0) (x : Input e t ht n),
  observed e t ht (width e t ht n) (env e t ht) x = true

private theorem written : (q e t ht).curried (history e t ht) = Statement e t ht := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private theorem targets : (q e t ht).Targets (history e t ht) ↔ e = true := by
  rw [Shallow.Sized.History.Goal.targets_iff, ← Shallow.Sized.History.Goal.curried_eq, written]
  unfold Statement
  simp only [exactValue]
  let _ := (prep e t ht).types
  let empty := (((dom e t ht).arg.erase (width e t ht 0).val).denote (env e t ht)).point
  exact ⟨fun h => h 0 Fin.elim0 empty, fun h _ _ _ => h⟩

/-- This is the only goal of the three-file history. The false-guard
variant already fails on the empty vector. -/
private theorem imported : (history e t ht).Targets ↔ e = true := by
  have only : (history e t ht).files.goals = [q e t ht] := by rcases ht with rfl | rfl <;> cases e <;> lem_rfl
  rw [Shallow.Sized.History.Linked.Targets, only, List.forall_mem_singleton, targets]

private def bounded := lem_files% ["bound.lem" => "indreln [accept : forall 'a ''n. ''n >= 1 => vector 'a ''n -> bool]
  mk : forall v. true ==> accept v
"]

private def impossible := lem_files% ["empty.lem" => "indreln [accept : forall ''n. ''n = 0, ''n >= 1 => vector bool ''n -> bool]
  mk : forall v. true ==> accept v
"]

private def emptyDecl := (impossible.val.head?.get (by lem_rfl)).decls.head?.get (by lem_rfl)
private def badHeader := ((parts? emptyDecl.val).get (by lem_rfl)).1
private def badRanges := (badHeader.scheme.quant.getD ⟨[], [], []⟩).ranges

private theorem impossible_domain {D L w ns rs} (f : @Family D L w ns [badHeader] rs) : False := by
  obtain ⟨env, h⟩ := f.domain
  have hits : ∀ k ∈ badRanges, Numeric.Source.rangeHolds env k := h (0 : Fin 1)
  have z := hits _ (List.get_mem badRanges ⟨0, of_decide_eq_true (by lem_rfl)⟩)
  have p := hits _ (List.get_mem badRanges ⟨1, of_decide_eq_true (by lem_rfl)⟩)
  change env "n" = 0 at z
  change env "n" ≥ 1 at p
  omega

private def wrong := lem_files% ["wrong.lem" => "indreln [accept : forall ''n. vector bool ''n -> bool]
  mk : forall v. true ==> accept not_v
"]

private noncomputable def probe (xs : List Surface.File) (t : Surface.Target) : Option Numeric.FamilyProfile := do
  let some p := (Standard.prepare t xs).toOption | none
  let L := ordinary p.types
  let some b := (Elaboration.linkFilesWith (rules p L) p.types (over p L Unary.supply) xs).toOption | none
  let some (_, k) := b.world.families.head? | none
  some k.profile

private def shape (p : Numeric.FamilyProfile) :=
  (p.arity, p.lengths, decide (Numeric.Satisfies p.scheme.ranges (fun _ => 0)),
    decide (Numeric.Satisfies p.scheme.ranges (fun _ => 1)))

-- The pin rejects this assertion before emission. The repository
-- accepts the specialization. Check the link separately from its truth.
private def fixed := lem_files% ["fixed.lem" => "import Accept
assert linked : Accept.accept [|true|]
"]

private def fixedFiles := (sources e).2.append fixed
private def fixedPrep := (Standard.prepare t (fixedFiles e).val).toOption.get
  (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)

private noncomputable def fixedLink :=
  let p := fixedPrep e t ht
  (fixedFiles e).link (rules p (ordinary p.types)) p.types (over p (ordinary p.types) Unary.supply)
    (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)

private noncomputable def verdict := Shallow.namedClaim (fixedLink e t ht).development
  ["Fixed", "linked"] (by rcases ht with rfl | rfl <;> cases e <;> lem_rfl)

-- The width-one function is constant. Recover it without reducing
-- the representation casts in the vector literal argument.
section
open Core
private def constantHead {F : Fragment} (T : TypeModel) (M : @Model T F)
    (a : Ty 0) (u : Term F Fin.elim0 a) (r : Bool) : Prop :=
  letI := T
  match u with
  | .app f _ => ∀ x, HEq (f.value M Fin.elim0 x) r
  | _ => False

private theorem constantHead_sound {F : Fragment} (T : TypeModel) (M : @Model T F)
    (a : Ty 0) (u : Term F (d := 0) Fin.elim0 a) (r : Bool) :
    constantHead T M a u r → HEq (@Term.value _ _ _ _ M u Fin.elim0) r := by
  cases u <;> first | exact False.elim | exact fun h => h _

private def CheckedConst {w} (c : Elaboration.Claim w) (r : Bool) :=
  constantHead w.types w.runtime .bool c.term r

private theorem same :
    CheckedConst (verdict e t ht).claim e =
      (∀ x : Input e t ht 1, HEq (observed e t ht (width e t ht 1) (env e t ht) x) e) := by
  rcases ht with rfl | rfl <;> cases e <;> lem_rfl

private theorem checked_sound {w} (c : Elaboration.Claim w) (r : Bool) (h : CheckedConst c r) : c.run = r :=
  eq_of_heq (constantHead_sound w.types w.runtime .bool c.term r h)

private theorem direct : (verdict e t ht).claim.run = e := by
  apply checked_sound
  rw [same, exactValue]
  exact fun _ => HEq.rfl

end

include ht in
private theorem bounded_ok : (probe bounded.val t).map shape = some (1, 1, false, true) := by
  rcases ht with rfl | rfl <;> lem_rfl

include ht in
private theorem rejected :
    (Standard.linkFiles t pass.val).toOption.isNone = true ∧
      probe impossible.val t = none ∧ probe wrong.val t = none := by
  rcases ht with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> lem_rfl

run_elab do
  for name in [``Headers.admits_iff, ``Headers.read, ``Headers.symbolEq_iff, ``Family.fromReader_exact, ``Family.compiled,
      ``Family.isLeast, ``Family.member, ``Batch.generic_member, ``Family.hol4, ``Family.isabelle, ``Family.isabelle_at,
      ``Batch.specifies_iff,
      ``Evidence.canonical, ``Evidence.preserved, ``Evidence.assigned, ``Evidence.tree_at, ``Evidence.input, ``owns_standard,
      ``Unary.admitted, ``source, ``matched, ``parameters, ``profile_ok, ``all_lengths, ``exactValue,
      ``imported, ``direct, ``bounded_ok,
      ``Family.domain, ``impossible_domain, ``rejected] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Sized.Tests
