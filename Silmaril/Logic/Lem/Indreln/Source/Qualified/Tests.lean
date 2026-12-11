module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Read
import Silmaril.Logic.Lem.Indreln.Positive.Compile.Transport
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Targets
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Whole
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Logic.Lem.Numeric.Shallow.Defs
meta import Lean.Util.CollectAxioms

/-! # The written method decides the predicate at every carrier -/

namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Tests
open scoped Shallow
open Core

private def rel := lem_files% ["rel.lem" => "class (C 'a) val pick : 'a -> bool end
indreln [R : forall 'a. C 'a => 'a -> bool]
  intro : forall x. pick x ==> R x
"]

private def client := lem_files% ["client.lem" => "import Rel
module Export = Rel
"]

private def files := rel.append client

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

private def prep := (Shallow.success (Standard.prepare t files.val) (by rcases ht with rfl | rfl <;> lem_rfl)).val

private noncomputable def opts := over (prep t ht) (checked t)

private noncomputable def linked :=
  files.link _ _ (opts t ht) (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem linked_ok : Elaboration.linkSourcesWith _ _ (opts t ht) _ = .ok (linked t ht) :=
  files.link_ok _

private abbrev funTy : Numeric.Ty 1 0 := .arr (.param 0) .bool
private abbrev profile : Numeric.FamilyProfile := ⟨1, 0, [], .arr (.prod funTy .bool) funTy⟩
private noncomputable def value :=
  (Shallow.family? (linked t ht).development ["Client", "Export", "R"] profile).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private abbrev a : Ty 1 := .param 0
private abbrev predicate := a.arr .bool
private abbrev arg : Telescope 1 := ⟨1, fun _ => a⟩
private abbrev sig : Signature 1 1 := fun _ => arg
private abbrev dict : Telescope 1 := ⟨1, fun _ => .prod predicate .bool⟩
private abbrev Γ := Binders.under (Binders.under (predicateTypes sig) dict.types) arg.types

private def row : Indreln.Positive.Clause Data.fragment sig dict :=
  let x : Term Data.fragment Γ a := .var (Γ := Γ) (0 : Fin 3)
  let d : Term Data.fragment Γ (.prod predicate .bool) := .var (Γ := Γ) (1 : Fin 3)
  ⟨arg, .app (.app (Data.fst predicate .bool) d) x, 0, fun _ => x⟩

private def term := Indreln.Positive.Compile.withInputs [row] 0

private theorem linkValue (δ : TyEnv 1) :
    letI := (prep t ht).types
    (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) δ =
      term.value (Compile.model Data.model) δ := by
  rcases ht with rfl | rfl <;> lem_rfl

section
variable {T : TypeModel} (δ : TyEnv 1) (pick : @Val 1 T δ predicate) (stop : Bool)

private abbrev ds : Env δ dict.types := fun _ => (pick, stop)

private theorem firing (X : Relations T sig δ) (xs : Args T sig δ 0) :
    xs ∈ Indreln.Positive.consequencesAt Data.model δ (ds δ pick stop) [row] X 0 ↔
      pick (xs (0 : Fin 1)) = true := by
  constructor
  · rintro ⟨r, hr, ρ, h, hit⟩
    obtain rfl := List.mem_singleton.mp hr
    have eq := congrArg (fun z : Fact T sig δ => show Val δ a from z.2 (0 : Fin 1)) hit
    change ρ (0 : Fin 1) = xs (0 : Fin 1) at eq
    rw [← eq]; exact h
  · intro h
    refine ⟨row, by simp, xs, h, ?_⟩
    apply congrArg (Sigma.mk (0 : Fin 1))
    funext i; cases Fin.eq_zero i; rfl

private theorem result :
    term.value (Compile.model (@Data.model T)) δ (pick, stop) = pick := by
  let ys := ds δ pick stop
  have h := Indreln.Positive.monotone_of_direct Data.model δ ys [row] (by decide +kernel)
  have law := Indreln.Positive.Compile.valueAt [row] Data.model δ ys 0 h
  apply law.trans
  apply applyPred_ext; intro xs
  change xs ∈ relations (characteristic _) 0 ↔ _
  rw [relations_characteristic, ← Indreln.Positive.unfoldAt]
  exact firing δ pick stop _ xs
end

/-- The spelling passes through a module alias. Opposite methods at
the same type give different predicates. -/
private theorem imported (δ : TyEnv 1) (pick : @Val 1 (prep t ht).types δ predicate) (stop : Bool) :
    (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) δ (pick, stop) = pick :=
  (congrFun (linkValue t ht δ) (pick, stop)).trans (result δ pick stop)

private def read :=
  let p := prep t ht
  let i := (Numeric.Class.base p).trans (base p)
  ((reader p).atTypes p.types).union (Classes.Reconstruction.Declarations.installReaderWith p i)

private theorem covered : ((read t ht).files? (linked t ht).development.files rfl rfl).isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem matched :
    let p := prep t ht
    ∃ x : Reconstruction.Whole.BatchTree _ (rules p).target files.val (Reconstruction.eraseBuild (linked t ht).development),
      x.Matches ((alignment p).union (Classes.Reconstruction.Declarations.law
        (p.classes.trans ((Numeric.Class.base p).trans (base p))))) :=
  (read t ht).covers (linked t ht).development rfl rfl (covered t ht)

include ht in
private theorem strict : (Standard.linkFiles t files.val).toOption.isNone := by
  rcases ht with rfl | rfl <;> lem_rfl

private def instances := lem_files% ["client.lem" => "open import Rel
instance (C bool)
  let pick x = x
end
let check_true = R true
let check_false = R false
"]

private noncomputable def calls :=
  (rel.append instances).link _ _ (opts t ht) (by rcases ht with rfl | rfl <;> lem_rfl)

private def key (b : Bool) := ["Client", if b then "check_true" else "check_false"]

private noncomputable def answer (b : Bool) :=
  (Shallow.value? (calls t ht).development (key b) ⟨0, .bool⟩).get
    (by rcases ht with rfl | rfl <;> cases b <;> lem_rfl)

private abbrev boolEnv : TyEnv 1 := fun _ => ⟨Bool, false⟩

private theorem call_eq (b : Bool) :
    (answer t ht b).apply Fin.elim0 = (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile])
      boolEnv (id, true) b := by
  rcases ht with rfl | rfl <;> cases b <;> lem_rfl

private theorem ground (b : Bool) : (answer t ht b).apply Fin.elim0 = b :=
  (call_eq t ht b).trans (congrFun (imported t ht boolEnv id true) b)

private theorem distinguishes (b : Bool) :
    (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) boolEnv (id, true) b ≠
    (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) boolEnv (Bool.not, true) b := by
  intro eq
  have bad : b = !b := (congrFun (imported t ht boolEnv id true) b).symm.trans
    (eq.trans (congrFun (imported t ht boolEnv Bool.not true) b))
  cases b <;> cases bad

private theorem hol4 (δ : TyEnv 1) (V : HOL4.FromLem.Family.Vocabulary 1) :
    letI := (prep t ht).types
    HOL4.FromLem.Family.read V term "R" (Compile.model Data.model) δ =
      (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) δ :=
  (HOL4.FromLem.Family.read_eq ..).trans (linkValue t ht δ).symm

private theorem isabelle (δ : TyEnv 1) :
    letI := (prep t ht).types
    ToIsabelle.value (ToIsabelle.encodeTable (Compile.model Data.model)) term δ =
      ToIsabelle.nativeEquiv (prep t ht).types δ (Ty.arrows dict.types (predicateTypes sig 0))
        ((value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) δ) := by
  let _ := (prep t ht).types
  rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable]
  exact congrArg _ (linkValue t ht δ).symm

private def wrong := lem_files% ["wrong.lem" => "class (C 'a) val pick : 'a -> bool end
class (Other 'a) val skip : 'a -> bool end
indreln [R : forall 'a. Other 'a => 'a -> bool]
  intro : forall x. pick x ==> R x
"]

private def negative := lem_files% ["negative.lem" => "class (C 'a) val pick : 'a -> bool end
indreln [R : forall 'a. C 'a => 'a -> bool]
  intro : forall x. (if R x then false else pick x) ==> R x
"]

private theorem rejected :
    (Elaboration.linkFilesWith _ _ (opts t ht) wrong.val).toOption.isNone ∧
    (Elaboration.linkFilesWith _ _ (opts t ht) negative.val).toOption.isNone := by
  rcases ht with rfl | rfl <;> constructor <;> lem_rfl

private def call := lem_files% ["client.lem" => "import Rel
let call x = Rel.R x
"]

private noncomputable def forwarded :=
  (rel.append call).link _ _ (opts t ht) (by rcases ht with rfl | rfl <;> lem_rfl)

private noncomputable def wrapper :=
  (Shallow.family? (forwarded t ht).development ["Client", "call"] profile).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem ok : Numeric.Satisfies profile.scheme.ranges Fin.elim0 := by simp [profile, Numeric.Satisfies]

/-- Replay the last job on its original scope. The numeric installer
interprets the term on provably equal vector carriers. -/
private noncomputable def job := (CrossTarget.Scheduled.sites (forwarded t ht).development.files).getLast
  (by rcases ht with rfl | rfl <;> decide +kernel)

private abbrev Forward (F : Fragment) := Definitions F profile.scheme.fragment

private def body? {z fs} (p : Standard.Prepared z)
    (b : Elaboration.DevelopmentWith (rules p) p.types fs) (j : CrossTarget.Scheduled.Site b.world) :
    Option (Forward j.before.frag) := do
  let w := j.before
  let hr := j.through.rules_eq.symm.trans b.files.extension.rules_eq
  let hd := j.through.types_eq.symm.trans b.files.extension.types_eq
  let num := p.numericPart.trans ((Numeric.Class.base p).trans (base p))
  let V := Numeric.Adapter.operations {num with primitives := p.vectors.symm ▸ num.primitives} hr (hd.trans p.vectors.symm)
  let .value (.plain _ bd) := j.decl.val | none
  let (x, rhs) ← Elaboration.bindingRhs bd
  let c := context p (base p) w hr
  let a ← (Numeric.Class.Qualified.checkBody w c.notes j.scope x.val rhs
    (4 * j.decl.span.stop.offset + 1) .absent (some c.site)).toOption
  if eq : a.sig.lower.profile = profile then
    let D : Definitions w.frag a.sig.lower.profile.scheme.fragment :=
      Numeric.Adapter.definitions (w.dataIncludes hr V.types) V.vec a.sig.lower.scheme a.term
    return cast (congrArg (fun (s : Numeric.FamilyProfile) => Definitions w.frag s.scheme.fragment) eq) D
  else none

private noncomputable def impl := (body? (prep t ht) (forwarded t ht).development (job t ht)).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

section
attribute [local irreducible] job impl prep forwarded linked
private noncomputable def parent := (job t ht).before
private theorem same : (parent t ht).types = Numeric.Vector.types (prep t ht).types :=
  (job t ht).through.types_eq.symm.trans ((forwarded t ht).development.files.extension.types_eq.trans (prep t ht).vectors.symm)

private def table {A B : TypeModel} {F : Fragment} (h : A = B) (M : @Model A F) (q : Forward F)
    (δ : TyEnv 1) : ((δ 0).carrier → Bool) × Bool → (δ 0).carrier → Bool :=
  (h.symm ▸ (@Definitions.model B _ _ q (h ▸ M)) : @Model A profile.scheme.fragment) _ (.mk Fin.elim0 ok) δ

private theorem transport {A B : TypeModel} {F : Fragment} (h : A = B) (M : @Model A F) (q : Forward F)
    (δ : TyEnv 1) : table h M q δ = table rfl M q δ := by cases h; rfl

private noncomputable def replay (δ : TyEnv 1) := table (same t ht) (parent t ht).runtime (impl t ht) δ
private noncomputable def uncast (δ : TyEnv 1) := table rfl (parent t ht).runtime (impl t ht) δ

private theorem issued (δ : TyEnv 1) : (wrapper t ht).apply Fin.elim0 ok δ = replay t ht δ := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem evaluated (δ : TyEnv 1) : uncast t ht δ = (value t ht).apply Fin.elim0 ok (fun _ => δ 0) := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem forwarding (δ : TyEnv 1) :
    (wrapper t ht).apply Fin.elim0 ok δ = (value t ht).apply Fin.elim0 ok δ := by
  have eq : (fun _ : Fin 1 => δ 0) = δ := funext fun i => congrArg δ (Fin.eq_zero i).symm
  rw [← eq]
  exact (issued t ht (fun _ => δ 0)).trans ((transport (same t ht) _ _ _).trans (evaluated t ht _))
end

/-- A dictionary-independent predicate cannot satisfy these method
equations at the same carrier for both lexical arguments. -/
private theorem no_common (b : Bool) :
    ¬ ∃ r : Bool → Bool, ∀ pick : Bool → Bool,
      r b = (value t ht).apply Fin.elim0 (by simp [Numeric.Satisfies, profile]) boolEnv (pick, true) b := by
  rintro ⟨r, eq⟩; exact distinguishes t ht b ((eq id).symm.trans (eq Bool.not))

run_cmd do
  for n in [``Headers.constraints, ``Family.fromReader_exact, ``Family.specifies_iff, ``Family.leastAt, ``Family.hol4,
      ``Family.hol_eval_iff, ``Family.hol4_equation, ``site_admitted, ``Family.isabelle_at, ``Family.isabelle, ``Evidence.tree_at, ``Evidence.linked,
      ``Indreln.Positive.Compile.withInputs_map, ``Batch.generic_least, ``Batch.recorded,
      ``linked_ok, ``matched, ``strict, ``imported, ``distinguishes, ``ground, ``forwarding, ``no_common, ``hol4, ``isabelle, ``rejected] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Tests
