module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Targets
import Silmaril.Logic.Lem.Pattern.Source.Whole.Read
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # File patterns that match their own initializer but miss on other inputs -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.HitTests
open Core Elaboration Reconstruction Reconstruction.Whole Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 4096

private def base := lem_files% ["pos.lem" =>
  "let [x] = [true]
   let [a;b] = [true;false]
   let [f;g] = [(fun x -> x);(fun y -> y)]"]
private def use := lem_files% ["client.lem" =>
  "import Pos
   let pair = (Pos.a,Pos.b)
   let left = Pos.f Pos.x"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def start (isa : Bool) := base.standard (target isa) (by cases isa <;> lem_rfl)
private def continued (isa : Bool) := use.resume (start isa) (by cases isa <;> lem_rfl)

example : (CrossTarget.Spine.checkStrict (.standard (continued false)) (.standard (continued true))).isOk := by
  lem_rfl

private theorem covered (isa : Bool) :
    let d := continued isa
    let A := Guarded.alignment d.prepared Alignment.ordinary.install
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development),
      x.Matches (A.union (law d.prepared.patterns A)) :=
  let a := (continued isa).prepared
  let R := Guarded.expressions a 16
  (R.union (standard a R 16)).covers _ rfl rfl (by cases isa <;> lem_rfl)

private def slot (isa first : Bool) :=
  (Shallow.value? (continued isa).development ["Pos",if first then "a" else "b"] ⟨0,.bool⟩).get
    (by cases isa <;> cases first <;> lem_rfl)
private theorem available (isa first : Bool) :
    ((continued isa).development.world.bodyAt (slot isa first).key).isSome := by
  cases isa <;> cases first <;> lem_rfl
private theorem atSlot (isa first : Bool) : (slot isa first).apply Fin.elim0 = first := by
  cases isa <;> cases first <;> lem_rfl

example (first : Bool) (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) :
    (slot false first).readHOL4 (available false first) V stem Fin.elim0 = first :=
  ((slot false first).readHOL4_eq ..).trans (atSlot false first)
example (first : Bool) : (slot true first).readIsabelle (available true first) Fin.elim0 = first :=
  ((slot true first).readIsabelle_eq ..).trans (atSlot true first)
example (isa : Bool) :
    (original? (.id _) ["Pos","a"] ((slot isa false).saved (available isa false))).isNone := by
  cases isa <;> lem_rfl

private def fn (isa first : Bool) :=
  (Shallow.value? (continued isa).development ["Pos",if first then "f" else "g"]
    ⟨1,.arr (.param 0) (.param 0)⟩).get (by cases isa <;> cases first <;> lem_rfl)
example (isa first : Bool) (δ : TyEnv 1) (x : (δ 0).carrier) : (fn isa first).apply δ x = x := by
  cases isa <;> cases first <;> lem_rfl

private def left (isa : Bool) :=
  (Shallow.value? (continued isa).development ["Client","left"] ⟨0,.bool⟩).get (by cases isa <;> lem_rfl)
example (isa : Bool) : (left isa).apply Fin.elim0 = true := by cases isa <;> lem_rfl

private def bad := lem_files% [
  "neg.lem" => "let [x] = [true;false]",
  "empty.lem" => "let [_] = ([] : list bool)",
  "test.lem" => "let [false;x] = [true;false]",
  "duplicate.lem" => "let [x;x] = [true;false]"]

example (isa : Bool) : bad.val.all (fun f => !(Standard.linkFiles (target isa) [f]).isOk) := by
  cases isa <;> lem_rfl

-- At any specialization, a second element makes the singleton
-- impossible in every model of the views, whatever its selectors do.
private theorem refute {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
    {n : Nat} {a : Ty n} (D : Includes M Data.model) (P : Includes M Primitives.model)
    (u : Closed F (.list a)) (δ : TyEnv n) (x y : Val δ a) (eq : u.value M δ = [x,y]) :
    ¬ Linker.Hits (Pat.sequence D P [.bind "x"]) u := by
  intro hit
  obtain ⟨σ,h⟩ := hit δ
  obtain ⟨_,_,e,_,_,_,⟨rfl,_⟩,_⟩ := (Pat.matches_cons D P δ [] _ _ _ _ σ).mp h
  cases eq.symm.trans e

example {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
    (D : Includes M Data.model) (P : Includes M Primitives.model) (L : Includes M Lists.model) :
    let cons := (Lists.cons (n := 0) .bool).map L.hom
    let xs := .app (.app cons (.bool false)) ((Lists.nil .bool).map L.hom)
    ¬ Linker.Hits (Pat.sequence D P [.bind "x"]) (.app (.app cons (.bool true)) xs) := by
  apply refute (a := .bool) D P _ Fin.elim0 true false
  simp only [Term.value, Term.eval, Includes.eval, Lists.eval_cons, Lists.eval_nil]
  rfl

-- A client for a computable monomorphic runtime can prove the full test
-- directly. There is only one type assignment in this case.
private def supplied (w : World) : Linker.HitCheck w := fun s ps => match ps with
  | [] => fun _ _ {o _} p u =>
    letI := w.types
    letI := o
    if active : w.rules.isSome then
      let D : Includes w.runtime Data.model := ⟨w.data,w.dataLaw active⟩
      if ok : (show Bool from (p.test D u).value w.runtime Fin.elim0) = true then
        some ⟨(Linker.hits_iff_test D p u).mpr fun δ => by
          have eq : δ = Fin.elim0 := funext fun i => i.elim0
          exact eq.symm ▸ ok⟩
      else none
    else none
  | x :: xs => Linker.autoHit w s (x :: xs)

private def extra := lem_files% ["bits.lem" => "let [true;a;b] = [true;false;true]"]
private def miss := lem_files% ["bits.lem" => "let [true;a;b] = [false;false;true]"]
private def plan (isa : Bool) := (start isa).prepared
private def hooks (isa : Bool) :=
  withHits (plan isa) (.refl _) (plan isa).hooks (fun w _ _ => supplied w)
private def proofJob (isa : Bool) :=
  extra.link _ _ (hooks isa) (by cases isa <;> lem_rfl)

example (isa : Bool) : (linkFilesWith _ _ (plan isa).hooks extra.val).isOk = false := by
  cases isa <;> lem_rfl
example (isa : Bool) : (linkFilesWith _ _ (hooks isa) miss.val).isOk = false := by
  cases isa <;> lem_rfl

-- The default reader cannot certify this element test even after the
-- custom installer saved both projections.
example (isa : Bool) :
    let R := Guarded.expressions (plan isa) 16
    ((R.union (standard (plan isa) R 16)).files? (proofJob isa).development.files rfl rfl).isNone := by
  cases isa <;> lem_rfl

private theorem suppliedCoverage (isa : Bool) :
    let d := proofJob isa
    let A := Guarded.alignment (plan isa) Alignment.ordinary.install
    ∃ x : BatchTree _ (plan isa).rules.target d.inputs (eraseBuild d.development),
      x.Matches (A.union (law (plan isa).patterns A)) :=
  let a := plan isa
  let R := Guarded.expressions a 16
  let all := R.union (reader a (.refl _) (hooks isa) R 16 (fun w _ _ => supplied w))
  all.covers _ rfl rfl (by cases isa <;> lem_rfl)

run_elab do
  for name in [``Linker.hits_iff_test, ``Linker.binds_iff_hits, ``Linker.autoHit, ``Linker.project_targets,
      ``Original.after, ``Header.Matches.simultaneous, ``covered, ``refute, ``suppliedCoverage] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.HitTests
