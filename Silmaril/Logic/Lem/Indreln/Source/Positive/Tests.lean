module

import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Indreln.Source.Positive.Read
import Silmaril.Logic.Lem.Indreln.Source.Positive.Whole
import Silmaril.Logic.Lem.Numeric.Adapter.Defs
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
meta import Lean.Util.CollectAxioms

/-! # Exact annotated guards and vector heads through both file selections -/

namespace Silmaril.Logic.Lem.Indreln.Source.Positive.Tests
open Core Reconstruction.Expression
open Elaboration (World Component)
open scoped Shallow
set_option maxRecDepth 32768

private def files := lem_files% [
  "use.lem" => "import Yes
let v = Yes.yes true
assert check_v : v",
  "yes.lem" => "indreln [yes : bool -> bool]
  intro : forall x. (x : bool) ==> yes x",
  "singleton.lem" => "indreln [singleton : vector bool 1 -> bool]
  intro : forall x. true ==> singleton [| x |]",
  "carry.lem" => "indreln [carry : bool -> bool]
  seed : forall. true ==> carry true
and follow : forall x. (fun carry -> carry true) carry ==> carry x"]

private abbrev D := Numeric.Vector.types .unit
private def language : Dialect D :=
  ⟨fun _ _ ps => Numeric.Source.Meaning.Closed ps, fun _ ht _ _ δ =>
    Read.Mixed.onTypes ht.symm (Numeric.Source.Meaning.Vectors.value .unit δ)⟩

private abbrev sig (a : Ty 0) : Signature 0 1 := fun _ => ⟨1, fun _ => a⟩
private abbrev bit : Telescope 0 := ⟨1, fun _ => .bool⟩
private abbrev vec := Numeric.Vector.vec (Ty.bool : Ty 0) 1

private def x (F : Fragment) (a : Ty 0) : Term F (Binders.under (predicateTypes (sig a)) bit.types) .bool :=
  .var (Γ := Binders.under (predicateTypes (sig a)) bit.types) (0 : Fin 2)

private def yes (F : Fragment) : Indreln.Positive.Clause F (sig .bool) :=
  ⟨bit, x F .bool, 0, fun _ => x F .bool⟩

private def singleton {F} (f : Hom Numeric.Vector.fragment F) : Indreln.Positive.Clause F (sig vec) :=
  ⟨bit, .bool true, 0, fun _ => Numeric.Vector.build f .bool 1 (fun _ => x F vec)⟩

private def propose (w : World) {a} (r : Indreln.Positive.Clause w.frag (sig a))
    (stable : letI := w.types; ∀ δ ρ Y Z, (r.enabled w.runtime δ Y ρ ↔ r.enabled w.runtime δ Z ρ) ∧
      r.result w.runtime δ Y ρ = r.result w.runtime δ Z ρ) : Proposal w [] 1 1 where
  sig := sig a
  clauses _ := r
  mono δ := by
    let _ := w.types
    apply Indreln.Positive.monotone_of
    · intro v hv; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      exact fun ρ Y Z _ => (stable δ ρ Y Z).1.mp
    · intro v hv; obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      exact fun ρ Y Z _ _ => (stable δ ρ Y Z).2

private def proposeYes (w : World) := propose w (yes w.frag) fun _ _ _ _ => ⟨Iff.rfl, rfl⟩
private def proposeVec (w : World) (f : Hom Numeric.Vector.fragment w.frag) :=
  propose w (singleton f) fun _ _ _ _ => ⟨Iff.rfl, rfl⟩

-- In the second clause the candidate is passed as a value. Inside
-- the lambda its name belongs to a different (nearest) binder.
private def seed (F : Fragment) : Indreln.Positive.Clause F (sig .bool) :=
  ⟨⟨0, Fin.elim0⟩, .bool true, 0, fun _ => .bool true⟩

private def follow (F : Fragment) : Indreln.Positive.Clause F (sig .bool) :=
  let Γ := Binders.under (predicateTypes (sig .bool)) bit.types
  let candidate : Term F Γ (.arr .bool .bool) := .var (Γ := Γ) (1 : Fin 2)
  let p : Term F (Γ.push (.arr .bool .bool)) (.arr .bool .bool) :=
    .var (Γ := Γ.push (.arr .bool .bool)) (0 : Fin 3)
  ⟨bit, .app (.lam (.app p (.bool true))) candidate, 0, fun _ => x F .bool⟩

private theorem follow_iff {T : TypeModel} {F : Fragment} (M : Model F) (δ : TyEnv 0)
    (Y : Relations T (sig .bool) δ) (ρ : Env δ bit.types) :
    (follow F).enabled M δ Y ρ ↔ (fun _ => true) ∈ Y 0 := by
  change (fun _ => true) ∈ relations (characteristic Y) 0 ↔ _
  rw [relations_characteristic]

private def proposeCarry (w : World) : Proposal w [] 1 2 where
  sig := sig .bool
  clauses := Fin.cases (seed w.frag) (fun _ => follow w.frag)
  mono δ := by
    let _ := w.types
    apply Indreln.Positive.monotone_of
    · intro r hr; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact fun _ _ _ _ h => h
      · exact fun ρ Y Z le h => (follow_iff _ _ Z ρ).mpr (le 0 ((follow_iff _ _ Y ρ).mp h))
    · intro r hr; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> exact fun _ _ _ _ _ => rfl

private abbrev combined (t : Surface.Target) := (policy language t).union (Numeric.Adapter.rules t .unit) rfl

private theorem exclusive (t : Surface.Target) : Owns language (combined t) := by
  rintro w s span ts ms rs pub v d ((h | h) | ⟨_, h | h⟩)
  · exact h
  · cases h with | spec spec => cases spec
  · exact h.elim
  · exact h.elim

open Numeric.Source.Meaning (Vectors) in
private def supply (t : Surface.Target) : Supply language t (combined t) :=
  fun w on ht s d pub _ =>
    letI := D
    let num := Numeric.Adapter.operations
      (Component.right (a := policy language t) (b := Numeric.Adapter.rules t .unit) rfl) on ht
    let go := Read.read w s.visible (ps := []) _ _ (Vectors.proposer num.vec.hom).step 64
    let attempt {ts ms rs} (src : d.val = .relations ts ms rs) (p : Proposal w [] ms.length rs.length) :=
      (p.check? (L := language) (s := s) (t := t) (pub := pub) ht src go
        (fun δ => Read.Mixed.realizes_onTypes ht rfl (Vectors.realizes num.vec δ Vectors.ready))).map Subtype.val
    match src : d.val with
    | .relations _ [_] [_] => attempt src (proposeYes w) <|> attempt src (proposeVec w num.vec.hom)
    | .relations _ [_] [_, _] => attempt src (proposeCarry w)
    | _ => none

private noncomputable def compiler (t : Surface.Target) :=
  hooks (Component.left (D := D) (a := policy language t) (b := Numeric.Adapter.rules t .unit) rfl).rules (supply t)

private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private noncomputable def linked (isa : Bool) :=
  files.link (combined (target isa)) D (compiler (target isa)) (by cases isa <;> lem_rfl)
private noncomputable def verdict (isa : Bool) :=
  Shallow.namedClaim (linked isa).development ["Use", "check_v"] (by cases isa <;> lem_rfl)

private theorem source (i : Bool) :
    Elaboration.linkSourcesWith _ _ (compiler (target i)) _ = .ok (linked i) :=
  files.link_ok _

private theorem paired (i : Bool) :
    let b := (linked i).development
    b.files.jobs.length = 5 ∧ Nonempty (Development.adapted b).Model ∧
    Reconstruction.Whole.ChainReady (alignment language (target i)) (Reconstruction.eraseFiles b.files) ∧
    Standard.Denotation.Whole.Justified (alignment language (target i))
      (meaning language (target i)) b Development.pinned := by
  let b := (linked i).development
  have all := (((reader (exclusive (target i))).files? b.files rfl).get (by cases i <;> lem_rfl)).down
  exact ⟨by cases i <;> lem_rfl, ⟨Development.adaptedModel b⟩, all,
    Standard.Denotation.Whole.aligned all (fun _ h => h)⟩

private abbrev boot (i : Bool) := World.start (combined (target i)) D

private noncomputable def exportedYes (i : Bool) :=
  (Shallow.value? (linked i).development ["Yes", "yes"] ⟨0, .arr .bool .bool⟩).get
    (by cases i <;> lem_rfl)
private noncomputable def compiledYes (i : Bool) : Bool → Bool :=
  letI := D
  (Indreln.Positive.Compile.declaration [yes (boot i).frag] 0).value
    (Compile.model (boot i).runtime) Fin.elim0

private theorem ident (i : Bool) (x : Bool) : compiledYes i x = x := by
  let _ := D
  let w := boot i
  let M := w.runtime
  have mono : Monotone (Indreln.Positive.consequences M Fin.elim0 [yes w.frag]) :=
    (proposeYes w).mono Fin.elim0
  apply Bool.eq_iff_iff.mpr
  refine (Indreln.Positive.Compile.eval_declaration M Fin.elim0 _ mono 0 (fun _ => x)).trans ?_
  constructor
  · let Y : Relations D (sig .bool) Fin.elim0 := fun _ => {vs | vs (0 : Fin 1) = true}
    have cl : Indreln.Positive.Closed M Fin.elim0 [yes w.frag] Y := by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact fun _ h => h
    exact fun hx => Indreln.Positive.induction M Fin.elim0 _ mono cl 0 hx
  · intro hx
    exact Indreln.Positive.closed_denotes M Fin.elim0 _ mono _ (.head _) (fun _ => x) hx

private theorem yes_value (i : Bool) (x : Bool) : (exportedYes i).apply Fin.elim0 x = x := by
  have eq : (exportedYes i).apply Fin.elim0 = compiledYes i := by cases i <;> lem_rfl
  exact (congrFun eq x).trans (ident i x)

private theorem assertion (i : Bool) : (verdict i).Holds := by
  have eq : (verdict i).claim.run = (exportedYes i).apply Fin.elim0 true := by cases i <;> lem_rfl
  exact eq.trans (yes_value i true)

private noncomputable def exported (i : Bool) :=
  (Shallow.value? (linked i).development ["Singleton", "singleton"] ⟨0, .arr vec .bool⟩).get
    (by cases i <;> lem_rfl)
private def inclusion (i : Bool) :=
  letI := D
  (Numeric.Adapter.operations (Component.right (a := policy language (target i))
    (b := Numeric.Adapter.rules (target i) .unit) rfl) (w := boot i) rfl rfl).vec
private noncomputable def compiledVec (i : Bool) : (Fin 1 → Bool) → Bool :=
  letI := D
  (Indreln.Positive.Compile.declaration [singleton (inclusion i).hom] 0).value
    (Compile.model (boot i).runtime) Fin.elim0

private theorem totalVec (i : Bool) (xs : Fin 1 → Bool) : compiledVec i xs = true := by
  let _ := D
  let w := boot i
  let M := w.runtime
  let v := inclusion i
  have mono : Monotone (Indreln.Positive.consequences M Fin.elim0 [singleton v.hom]) :=
    (proposeVec w v.hom).mono Fin.elim0
  apply (Indreln.Positive.Compile.eval_declaration M Fin.elim0 _ mono 0 (fun _ => xs)).mpr
  have got := Indreln.Positive.closed_denotes M Fin.elim0 _ mono _ (.head _) (fun _ => xs 0) rfl
  have eq : (fun _ : Fin 1 => xs 0) = xs := by funext k; rw [Fin.eq_zero k]
  have head (Y : Relations D (sig vec) Fin.elim0) :
      (singleton v.hom).result M Fin.elim0 Y (fun _ => xs 0) = ⟨0, fun _ => xs⟩ := by
    apply congrArg (Sigma.mk 0)
    funext j
    let ρ : @Env _ _ D Fin.elim0 bit.types := fun _ => xs 0
    exact (Numeric.Vector.eval_build v Fin.elim0 (Binders.extend (characteristic Y) ρ) .bool 1
      (fun _ => x w.frag vec)).trans eq
  let Y := Indreln.Positive.denotes M Fin.elim0 _ mono
  exact (congrArg (·.holds Y) (head Y)).mp got

private theorem singleton_value (i : Bool) (xs : Fin 1 → Bool) :
    (exported i).apply Fin.elim0 xs = true := by
  have eq : (exported i).apply Fin.elim0 = compiledVec i := by cases i <;> lem_rfl
  exact (congrFun eq xs).trans (totalVec i xs)

private noncomputable def exportedCarry (i : Bool) :=
  (Shallow.value? (linked i).development ["Carry", "carry"] ⟨0, .arr .bool .bool⟩).get
    (by cases i <;> lem_rfl)

private noncomputable def compiledCarry (i : Bool) : Bool → Bool :=
  letI := D
  (Indreln.Positive.Compile.declaration [seed (boot i).frag, follow (boot i).frag] 0).value
    (Compile.model (boot i).runtime) Fin.elim0

private theorem carry_value (i : Bool) (b : Bool) : (exportedCarry i).apply Fin.elim0 b = true := by
  have eq : (exportedCarry i).apply Fin.elim0 = compiledCarry i := by cases i <;> lem_rfl
  refine (congrFun eq b).trans ?_
  let _ := D
  let w := boot i
  let M := w.runtime
  have mono : Monotone (Indreln.Positive.consequences M Fin.elim0 [seed w.frag, follow w.frag]) :=
    (proposeCarry w).mono Fin.elim0
  apply (Indreln.Positive.Compile.eval_declaration M Fin.elim0 _ mono 0 (fun _ => b)).mpr
  have cl := Indreln.Positive.closed_denotes M Fin.elim0 _ mono
  have first := cl _ (.head _) (fun j => j.elim0) rfl
  exact cl _ (.tail _ (.head _)) (fun _ => b) ((follow_iff _ _ _ _).mpr first)

-- Each change must invalidate the existing proposals, including a
-- same-typed vector child. A generator request must not be dropped.
private def altered := lem_files% [
  "bad.lem" => "indreln [yes : bool -> bool] intro : forall x. (x : nat) ==> yes x",
  "head.lem" => "indreln [singleton : vector bool 1 -> bool] intro : forall x. true ==> singleton [| false |]",
  "guard.lem" => "indreln [yes : bool -> bool] intro : forall x. yes x ==> yes x",
  "witness.lem" => "indreln [yes : bool -> bool witness type W;] intro : forall x. (x : bool) ==> yes x"]

private theorem refuses (i : Bool) :
    altered.val.map (fun f => (Elaboration.linkFilesWith _ _ (compiler (target i)) [f]).toOption.isSome)
      = [false, false, false, false] := by cases i <;> lem_rfl

run_elab do
  for n in [``Group.Agrees.contributes, ``Group.Agrees.closed_iff, ``Group.Agrees.monotone_of, ``Group.Agrees.member,
      ``Batch.specifies_unique, ``Batch.generic_member, ``Proposal.check?, ``Evidence.tree_at, ``Batch.issued, ``site_admitted,
      ``source, ``paired, ``yes_value, ``assertion, ``singleton_value, ``carry_value, ``refuses] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Positive.Tests
