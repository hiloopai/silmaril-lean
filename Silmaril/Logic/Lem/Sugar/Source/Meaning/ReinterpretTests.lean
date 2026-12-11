module

import Silmaril.Logic.Lem.Sugar.Source.Meaning.Reinterpret
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
import Silmaril.Logic.Lem.ToHOL.Shared.Thms
import Silmaril.Logic.Lem.Standard.Denotation.Thms

/-! # One source tree, two inputs satisfying the linked definitions -/

namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.ReinterpretTests
open Core Elaboration Reconstruction.Expression
open Pattern.Source.Completion (pointBasis rightPoint doKit)
open Lem.Standard.VerifiedTargets
open scoped Shallow
set_option maxRecDepth 65536

private def files := lem_files% ["seq.lem" => "
  type t 'a = list 'a
  val return : forall 'a. 'a -> list 'a
  let return x = [x]
  val bind : forall 'b 'a. list 'a -> ('a -> list 'b) -> list 'b
  let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]",
  "use.lem" => "import Seq module M = Seq
  val sample : list bool
  let sample = do M true <- [false;true]; in [false] end
  val selected : set bool
  let selected = {x | forall (x MEM sample) | exists (y IN {x}). y}"]

variable (isa : Bool)

private def target : Surface.Target := if isa then .isabelle else .hol
private def prep := (Shallow.success (Lem.Standard.prepare (target isa) files.val) (by cases isa <;> lem_rfl)).val
private def hooks :=
  let p := prep isa
  (Sugar.Standard.adapter p (pointBasis p) ⟨.fresh, rfl⟩).hooks
private def b := (files.link _ _ (hooks isa) (by cases isa <;> lem_rfl)).development
attribute [local irreducible] prep b

private abbrev w := (b isa).world
private abbrev ext := (b isa).files.extension

private def inc := Sugar.Standard.original (pointBasis (prep isa)) (prep isa).rules (D := (prep isa).types)
private def k := doKit (prep isa) (inc isa) (w isa) (ext isa).rules_eq (ext isa).types_eq
  (rightPoint (prep isa) (prep isa).rules)
private abbrev cfg (ns : Namespace) := (prep isa).sugar.config (w isa).frame ns [] (k isa)

-- No fixed operation may depend on a polymorphic completion.
private def keep (r : Ref (w isa).frag 0) : Bool :=
  (inputsOf (ext isa) r).all fun i => decide (i.scheme ≠ arbitraryScheme)

private def signature (sets : Bool) : Elaboration.Signature :=
  ⟨[], if sets then Sets.ty .bool else .list .bool⟩

private def checked {t r B fs} (d : Build t r B fs) {o : @Pattern.Observations d.world.types}
    (config : Namespace → @Config d.world.types o _ d.world.runtime 0)
    (sets : Bool) (permit : Ref d.world.frag 0 → Bool) :=
  letI := d.world.types
  letI := o
  let f := fun ns => restrict (ps := []) (fun r => permit r = true) (propose (ps := []) d.world (config ns))
  Read.definition? d ["Use", if sets then "selected" else "sample"] (signature sets) _ _
    (fun ns => (f ns).step) 16

private def check := checked (b isa) (cfg isa)

private def read (sets : Bool) := (check isa sets (keep isa)).get (by cases isa <;> cases sets <;> lem_rfl)

example (sets : Bool) : (check isa sets (fun _ => false)).isNone := by cases isa <;> cases sets <;> lem_rfl

attribute [local irreducible] read

example (sets : Bool) :
    let u := read isa sets
    Lowers (w isa) u.ns [] [] Fin.elim0 u.rhs.val (signature sets).result (u.value.saved u.available).erase :=
  (read isa sets).result.lowers (licensed_onRefs (ps := []) (O := (k isa).observations)
    (fun r => keep isa r = true)
    (standard_licensed (prep isa) (inc isa) (w isa) (ext isa).rules_eq _ [] (k isa)))

private abbrev Choice := (A : HOL.Pointed) → A.carrier

variable (choose : Choice)

-- Change the explicitly licensed input and restore every linked definition.
private def vary (u : World) (sym : u.frag.Const arbitraryScheme) : @Model u.types u.frag :=
  fun s c => if h : s = arbitraryScheme then
    if (u.symbolEq _ (h ▸ c) sym).isSome then
      h.symm ▸ (show ∀ δ : TyEnv 1, @Val _ u.types δ arbitraryScheme.body from fun δ => choose (δ 0))
    else u.runtime s c
  else u.runtime s c

private def miss : (w isa).frag.Const arbitraryScheme :=
  Pattern.Source.Completion.symbol (prep isa) (w isa) (ext isa).rules_eq (ext isa).types_eq
    (Pattern.Source.Completion.rightPoint (prep isa) (prep isa).rules)

section
variable {r : Rules} {D : TypeModel} {fs : List Surface.File} (d : DevelopmentWith r D fs)
    (sym : d.world.frag.Const arbitraryScheme)

private def raw : Interpretation d.world.frag := ⟨d.world.types, vary choose d.world sym⟩

private abbrev table := (raw choose d sym).reduct (includeImports d.files.extension)

private def model : @Model d.world.types d.world.frag :=
  (restore d.files.extension (table choose d sym)).terms

-- The filter checked only the fixed operations. Their residual references
-- avoid the varied scheme, even if a reference was defined in this link.
private theorem unchanged (x : Ref d.world.frag 0)
    (h : (inputsOf d.files.extension x).all (fun i => decide (i.scheme ≠ arbitraryScheme))) :
    letI := d.world.types
    x.eval (model choose d sym) Fin.elim0 = x.eval d.world.runtime Fin.elim0 := by
  let _ := d.world.types
  have v := restore_free d.files.extension (table choose d sym)
  refine same_of_inputs d.files.extension (A := model choose d sym) (B := d.world.runtime)
    v.1 (Development.adaptedModel d).property Fin.elim0 x ?_
  intro i hi
  have u : i.scheme ≠ arbitraryScheme := of_decide_eq_true (List.all_eq_true.mp h i hi)
  have eq : (model choose d sym).reduct (includeImports d.files.extension) = (table choose d sym).terms :=
    eq_of_heq (Interpretation.mk.inj v.2).2
  rw [eq]
  simp only [Ref.eval, table, raw, Interpretation.reduct, Model.reduct, vary, dite_eq_right u]

private theorem library : letI := d.world.types
    (model choose d sym).reduct d.world.data = Data.model ∧
    (model choose d sym).reduct d.world.lists = Lists.model := by
  let _ := d.world.types
  let e := d.files.extension
  let u := World.start r D
  have old : (model choose d sym).reduct e.hom = (raw choose d sym).terms.reduct e.hom :=
    eq_of_heq (Interpretation.mk.inj (ToHOL.Shared.restore_initial e (raw choose d sym))).2
  let inc := Development.inclusion Development.pinned e (Development.fixed u)
  have map : inc.hom = e.hom := Development.inclusion_hom ..
  have data : u.data.comp e.hom = d.world.data := map ▸ inc.data
  have lists : u.lists.comp e.hom = d.world.lists := map ▸ inc.lists
  have on : d.world.rules.isSome := by rw [e.rules_eq]; rfl
  constructor
  · rw [← d.world.dataLaw on, ← data]
    refine (congrArg (Model.reduct u.data) old).trans ?_
    funext s a; cases a <;> rfl
  · rw [← d.world.listsLaw on, ← lists]
    refine (congrArg (Model.reduct u.lists) old).trans ?_
    funext s a; cases a <;> rfl

variable {O : @Pattern.Observations d.world.types} (R : Namespace → @Config d.world.types O _ d.world.runtime 0)
  {path : Key} {sets : Bool}
  (u : Read.Definition d path (signature sets) (fun ns => code (ps := []) (O := O) (R ns))
    (fun ns => onRefs (ps := []) (O := O) (R ns)
      (fun x => (inputsOf d.files.extension x).all (fun i => decide (i.scheme ≠ arbitraryScheme)))))

private noncomputable def meaning : @Val _ d.world.types Fin.elim0 (signature sets).result :=
  letI := d.world.types
  letI := O
  let N := model choose d sym
  u.result.tree.denote N Fin.elim0 (valueIn (ps := []) (R u.ns) N Fin.elim0) (fun i => i.elim0)

-- Freshness and the stored body supply the export equation. The tree
-- supplies the original syntax and the operation checks for that body.
private theorem denotes (lib : @LibraryAt _ d.world.types _ (R u.ns).library (model choose d sym)) :
    model choose d sym _ u.value.symbol Fin.elim0 = meaning choose d sym R u := by
  let _ := d.world.types
  let _ := O
  have h := library choose d sym
  have stored : CrossTarget.Scheduled.Stored d.world u.value.key (u.value.saved u.available) := by
    let x := (d.world.bodyAt u.value.key).get u.available
    have eq := (Sigma.mk.inj (Option.some.inj (x.found.symm.trans u.value.found))).1
    exact ⟨x, (Option.some_get _).symm, Sigma.ext eq (eqRec_heq eq x.term).symm⟩
  have eq := Lem.Standard.Denotation.stored _ d.files.extension _ rfl u.value.found stored
    (restore_free _ (table choose d sym)).1
  exact (congrFun eq _).trans (congrFun (u.result.eval h.1 h.2
    (realizes_of_refs (ps := []) _ (model choose d sym) Fin.elim0 lib _ (unchanged choose d sym))) _)

end

private noncomputable def direct (sets : Bool) : @Val 0 (w isa).types Fin.elim0 (signature sets).result :=
  meaning choose (b isa) (miss isa) (cfg isa) (read isa sets)

private theorem linked (sets : Bool) :
    model choose (b isa) (miss isa) _ (read isa sets).value.symbol Fin.elim0 = direct isa choose sets :=
  denotes choose (b isa) (miss isa) (cfg isa) (read isa sets) (by
    refine Eq.mpr ?_ (library choose (b isa) (miss isa))
    cases isa <;> lem_rfl)

private abbrev bools : HOL.Pointed := ⟨List Bool, []⟩

private theorem run :
    direct isa choose false = ((choose bools).foldr List.cons []).foldr List.cons [false] := by
  refine (linked isa choose false).symm.trans ?_
  cases isa <;> lem_rfl

private noncomputable def selected : Bool → Bool :=
  cast (Sets.carrier (k isa).sets.realizes Fin.elim0 .bool) (direct isa choose true)

open Classical in
private noncomputable def chooseAt (xs : List Bool) : Choice :=
  fun A => if h : bools = A then cast (congrArg HOL.Pointed.carrier h) xs else A.point

private theorem chooseAt_eq (xs : List Bool) : chooseAt xs bools = xs := by
  unfold chooseAt; rw [dite_eq_left rfl]; rfl

private theorem sample (xs : List Bool) : direct isa (chooseAt xs) false = xs ++ [false] := by
  rw [run, chooseAt_eq]
  change (xs.foldr List.cons []).foldr List.cons [false] = xs ++ [false]
  simp

-- Expose the finite folds of the linked consumer before simplifying its
-- membership condition. Its input list is still symbolic.
private def neg (p : Bool) := if p then false else true

private def anyB (xs : List Bool) (g : Bool → Bool) :=
  neg (xs.foldr (fun x r => if neg (g x) then r else false) true)

private def image (xs : List Bool) (z : Bool) :=
  anyB xs (fun x => (if anyB [x] id then (fun y => anyB [x] (fun b => if b then y else neg y))
    else (fun _ => false)) z)

private theorem projected (z : Bool) :
    selected isa choose z = image (direct isa choose false) z := by
  refine (congrArg (fun v => (cast (Sets.carrier (k isa).sets.realizes Fin.elim0 .bool) v) z)
    (linked isa choose true).symm).trans (Eq.trans ?_ (congrArg (fun xs => image xs z) (linked isa choose false)))
  cases isa <;> lem_rfl

private theorem anyB_iff (xs : List Bool) (g : Bool → Bool) :
    anyB xs g = true ↔ ∃ x ∈ xs, g x = true := by
  induction xs with
  | nil => simp [anyB, neg]
  | cons x xs ih =>
    cases h : g x <;> simp [anyB, neg, h] at ih ⊢; assumption

private theorem image_iff (xs : List Bool) (z : Bool) :
    image xs z = true ↔ z ∈ xs ∧ z = true := by
  unfold image
  rw [anyB_iff]
  have eq (x : Bool) :
      (if anyB [x] id then (fun y => anyB [x] (fun b => if b then y else neg y)) else (fun _ => false)) z =
        true ↔ x = z ∧ z = true := by cases x <;> cases z <;> decide
  simp only [eq]
  exact ⟨fun ⟨_, h, e, yes⟩ => ⟨e ▸ h, yes⟩, fun ⟨h, yes⟩ => ⟨z, h, rfl, yes⟩⟩

private theorem member (z : Bool) :
    selected isa choose z = true ↔ z ∈ (show List Bool from direct isa choose false) ∧ z = true :=
  (iff_of_eq (congrArg (· = true) (projected isa choose z))).trans (image_iff _ _)

example : direct isa (chooseAt []) false = [false] ∧ selected isa (chooseAt []) true = false := by
  refine ⟨sample isa [], Bool.eq_false_iff.mpr ?_⟩
  rw [ne_eq, member, sample]
  decide

example : direct isa (chooseAt [true]) false = [true, false] ∧ selected isa (chooseAt [true]) true = true := by
  refine ⟨sample isa [true], ?_⟩
  rw [member, sample]
  decide

end Silmaril.Logic.Lem.Sugar.Source.Meaning.ReinterpretTests
