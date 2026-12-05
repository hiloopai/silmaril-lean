module

import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.ScalarRfSmt.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.SameLoc.Defs
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.CoreCopySmt.Defs
meta import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
meta import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
meta import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
meta import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
meta import Silmaril.Cerberus.Bmc.SameLoc.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreCopySmt

open Silmaril.Cerberus Silmaril.Logic.Smt
open Bmc.CoreVariadic Bmc.CoreCopySmt Bmc.Preexec Bmc.PreexecCat

private def symbolic : Inputs 2 :=
  ⟨fun i => .var (if i == 0 then "load_active" else "store_active"),
    fun _ => .var "read_present", fun _ => .var "write_present",
    fun _ => .var "read_value", fun _ => .var "write_value"⟩

private def symbolicDecls : List (String × Ty) :=
  [("load_active", .bool), ("store_active", .bool), ("read_present", .bool), ("write_present", .bool),
    ("read_value", .int), ("write_value", .int)]

private def model (ra wa rp wp : Bool) (value : Int) : Model
  | "load_active" => .bool ra
  | "store_active" => .bool wa
  | "read_present" => .bool rp
  | "write_present" => .bool wp
  | "read_value" => .int (-7)
  | "write_value" => .int value
  | _ => .bool false

private def eval (ra wa rp wp : Bool) (value : Int) : Option Val :=
  (copyTerm symbolic 0 1).eval symbolicDecls (model ra wa rp wp value)

#guard eval true true true true (-7) == some (.bool true)
#guard eval true true true true (-8) == some (.bool false)
#guard eval true true false true (-7) == some (.bool false)
#guard eval false true true true (-7) == some (.bool false)
#guard eval false false false false (-8) == some (.bool true)
#guard (copyTerm { symbolic with readResult := fun _ => .bool true, storePayload := fun _ => .bool true } 0 1).eval
  symbolicDecls (model true true true true (-7)) == none

open Core
private abbrev EE := E Codec.wireModel Unit
private abbrev PE := Pexpr Codec.wireModel BaseType Sym
private def key (i : Nat) : Sym := ⟨⟨[]⟩, i, .none⟩
private def p := key 1
private def ty : PE := .mk [] .ctype (.val (.ctype (.mk [] (.basic (.integer (.signed .int))))))
private def ptr (s : Sym) : PE := .mk [] (.object .pointer) (.sym s)
private def motifWithRhs (src dst bound rhs : Sym) : EE :=
  let ld : EE := .mk [] (.action (.mk .neg (.mk .unknown () (.load ty (ptr src) .relaxed))))
  let st : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.store false ty (ptr dst)
    (.mk [] (.loaded .integer) (.sym rhs)) .relaxed))))
  .mk [] (.wseq (.mk [] (.base (some bound, .loaded .integer))) ld st)

private def motif (src dst bound : Sym) : EE := motifWithRhs src dst bound bound

private def toy : EE := motif p p (key 2)
private def inputs : Bmc.CoreDirectData.InputKeys := fun k => k == p.key

open Bmc.WitnessSmt in
private def witnessOK {n : Nat} (x : Fixed n) (w : Choices n) : Bool :=
  (x.witness w).check x.active x.initial &&
    (match Bmc.Cat.RC11.program.evalChecks (x.env w) with
    | .ok bs => bs.all id
    | .error _ => false)

open Bmc.WitnessSmt in
private theorem witnessOK_iff {n : Nat} (x : Fixed n) (w : Choices n) :
    witnessOK x w = true ↔ Passes x w := by
  cases h : Bmc.Cat.RC11.program.evalChecks (x.env w) <;> simp [witnessOK, Passes, h]

open Bmc.WitnessSmt in
private def joined {n : Nat} (x : Fixed n) (copy : List Term) : Script :=
  Bmc.CatSmt.script (declarations n) (assertions x ++ copy)

-- Reuse the proven semantic evaluator rather than expanding the SMT
-- transitive-closure terms under `Script.Holds` for the regression.
open Bmc.WitnessSmt in
private def jointHolds {n : Nat} (x : Fixed n) (w : Choices n) (copy : List Term) : Bool :=
  witnessOK x w && copy.all (fun t => t.eval (declarations n) (encode w) == some (.bool true))

open Bmc.WitnessSmt in
private theorem joined_holds_iff {n : Nat} (x : Fixed n) (w : Choices n) (copy : List Term) :
    (joined x copy).Holds (encode w) ↔ jointHolds x w copy = true := by
  have h := script_holds_iff x (encode_wellTyped w) (encode_represents w)
  have append : (joined x copy).Holds (encode w) ↔ (script x).Holds (encode w) ∧
      copy.all (fun t => t.eval (declarations n) (encode w) == some (.bool true)) = true := by
    simp [joined, script, Bmc.CatSmt.script, Script.Holds, Script.decls, Script.asserts,
      List.filterMap_append, List.filterMap_map, and_assoc]
  rw [append, h, jointHolds, Bool.and_eq_true, witnessOK_iff]

open Bmc.WitnessSmt in
private def checkJoined {n : Nat} (x : Fixed n) (w : Choices n) (copy : List Term) : Bool :=
  @decide ((joined x copy).Holds (encode w)) (decidable_of_iff _ (joined_holds_iff x w copy).symm)

open Bmc.ScalarRfSmt Bmc.ScalarRfScript in
private def canonicalCheck {m : Bmc.CoreActionMetadata.Generated Unit} {raw : Edges} (table : CopyTable m raw)
    (sites : Sites (ids m.preexec).length) (x : Bmc.WitnessSmt.Fixed (ids m.preexec).length)
    (w : Bmc.WitnessSmt.Choices (ids m.preexec).length) (values : ScalarValues (ids m.preexec).length) : Bool :=
  let gate := gateFixed sites x
  let terms := Bmc.ScalarRfScript.inputs x.active
  let ρ := encode w values
  witnessOK gate w && (rfAssertions sites x terms ++ assertions table terms).all
    (fun t => t.eval (declarations (ids m.preexec).length) ρ == some (.bool true))

open Bmc.ScalarRfSmt Bmc.ScalarRfScript in
private theorem canonicalCheck_iff {m : Bmc.CoreActionMetadata.Generated Unit} {raw : Edges} (table : CopyTable m raw)
    (sites : Sites (ids m.preexec).length) (x : Bmc.WitnessSmt.Fixed (ids m.preexec).length)
    (w : Bmc.WitnessSmt.Choices (ids m.preexec).length) (values : ScalarValues (ids m.preexec).length) :
    (script table sites x).Holds (encode w values) ↔ canonicalCheck table sites x w values = true := by
  have hw := Bmc.WitnessSmt.script_holds_iff (gateFixed sites x)
    (by
      apply List.all_eq_true.mpr
      intro d h
      exact List.all_eq_true.mp (encode_sorted w values) d (List.mem_append_left _ h))
    (encode_represents w values)
  have ht : (declarations (ids m.preexec).length).all
      (fun d => (encode w values d.1).hasSort d.2) = true := encode_sorted w values
  rw [holds_iff_joint, JointHolds, hw, ← witnessOK_iff, ht]
  simp [canonicalCheck, Bmc.CoreCopySmt.Holds, List.all_eq_true, beq_iff_eq, or_imp, forall_and]

/-- A model of the bounded fixed witness assertions, not a C execution.
The span is supplied, and RF reads the only store at offset zero. -/
private def joint : Bool :=
  match Bmc.DirectScalarCandidate.compile Unit inputs toy with
  | none => false
  | some candidate => Id.run do
    let m := candidate.metadata
    let pre := m.preexec
    let table := candidate.table
    let [(read, write)] := table.pairs | return false
    let span : Vertex pre → Bmc.SameLoc.Span := fun _ => ⟨⟨100⟩, ⟨103⟩⟩
    let kind := fun i => (m.entry i).form.kind
    let some loc := Bmc.SameLoc.build kind span | return false
    let obs : Bmc.DirectScalarCandidate.Inputs candidate :=
      ⟨fun i => some ⟨.int, (span i).base.index, -128, 127⟩,
        fun _ => .ordinary 1, loc, fun _ => false, fun _ _ => false⟩
    let event : Vertex pre → Bmc.ConcreteRC11.Event := fun i => ⟨obs.thread i, (m.entry i).form⟩
    let active := fun i => activeB pre () (actionId pre i)
    let w : Bmc.WitnessSmt.Choices (ids pre).length := ⟨fun _ => write, fun i => i.val + 1⟩
    let run := fun (values : ScalarValues (ids pre).length) =>
      let facts : Bmc.BaseWitness.ValueFacts (ids pre).length :=
        ⟨fun _ => false, fun _ _ => false, fun i => (values.readResult i).isSome,
          fun _ => some true, fun r s =>
            (span r).base.index == (span s).base.index &&
              (match values.readResult r, values.storePayload s with
               | some l, some v => l == v
               | _, _ => false)⟩
      let md : Bmc.PreexecSmt.Metadata pre := ⟨event, loc, facts⟩
      let copy := Bmc.CoreCopySmt.assertions table (Inputs.literals active values)
      let checkScript : Decidable ((candidate.script () obs).Holds (Bmc.ScalarRfScript.encode w values)) :=
        decidable_of_iff _ (canonicalCheck_iff table obs.sites (candidate.fixed () obs) w values).symm
      (md.checkPartition && witnessOK (md.fixed ()) w, table.check () values, checkJoined (md.fixed ()) w copy,
        @decide _ checkScript)
    let values := fun (r s : Int) =>
      (⟨fun i => if i == read then some r else none, fun i => if i == write then some s else none⟩ :
        ScalarValues (ids pre).length)
    return pre.data.isEmpty && active read && active write &&
      run (values (-7) (-7)) == (true, true, true, true) && run (values (-7) (-8)) == (false, false, false, false)

#guard joint

open Core.Dynamics Bmc.DirectScalarCandidate in
private def bindingRegression : Bool := Id.run do
  let binder : Sym := ⟨⟨[]⟩, 2, .id "binder"⟩
  let rhsRef : Sym := ⟨⟨[]⟩, 2, .id "rhs"⟩
  let tree := motifWithRhs p p binder rhsRef
  let some candidate := Bmc.DirectScalarCandidate.compile Unit inputs tree | return false
  let [(_, pat, _, .mk _ (.action act))] := sequenceSites [] tree | return false
  let file : Program := ⟨none, .normal, ∅, ∅, ∅, [], ∅, ∅, ∅, ∅, ∅⟩
  let env := ((∅ : Env).insert rhsRef (specifiedInt 52)).insert p (specifiedInt 91)
  let some body := bindResult pat (-7) env | return false
  let rhs := Bmc.CoreStoreValue.evaluate file body act
  let [(read, write)] := candidate.table.pairs | return false
  let some (.loaded (.specified (.integer untouched))) := body.lookup p | return false
  return Bmc.CoreStoreValue.evaluate file env act == some 52 && rhs == some (-7) && untouched == 91 &&
    candidate.table.check () ⟨fun i => if i == read then some (-7) else none,
      fun i => if i == write then rhs else none⟩

#guard bindingRegression

-- The earlier operand evaluator accepts this literal form, but the strict
-- generator needs a motif binder, not a guessed constant payload.
private def constantStore : EE :=
  .mk [] (.action (.mk .pos (.mk .unknown () (.store false ty (ptr p)
    (.mk [] (.loaded .integer) (.val (.loaded (.specified (.integer (-7)))))) .relaxed))))

#guard (Bmc.DirectScalarCandidate.compile Unit inputs constantStore).isNone
#guard (Bmc.DirectScalarCandidate.compile Unit inputs
  (.mk [] (.if_ (.mk [] .boolean (.val .true)) (.mk [] (.pure (.mk [] .unit (.val .unit)))) constantStore))).isNone

private def inactiveToy : EE :=
  .mk [] (.if_ (.mk [] .boolean (.val .true)) (.mk [] (.pure (.mk [] .unit (.val .unit)))) toy)

#guard match h : generateDirect (σ := Unit) inputs inactiveToy with
  | none => false
  | some g =>
    let table := g.copyTable h
    let pre := (g.metadata h).preexec
    let active := fun i => activeB pre () (actionId pre i)
    let ts := assertions table (Inputs.literals active ⟨fun _ => none, fun _ => none⟩)
    ts.length == 1 && ts.all (fun t => t.eval [] (fun _ => .bool false) == some (.bool true))

open Bmc.ScalarRfSmt in
/-- Both loads select the *other arm's* store. The symbolic inputs on the
RF and copy sides are literally the same terms. The negative models change
only the observations, not the finite selector choices. -/
private def symbolicRfAndCopy : Bool :=
  let q := key 3
  let keys : Bmc.CoreDirectData.InputKeys := fun k => k == p.key || k == q.key
  let tree : EE := .mk [] (.par [motif p q (key 4), motif q p (key 5)])
  match h : generateDirect (σ := Unit) keys tree with
  | none => false
  | some g => Id.run do
    let m := g.metadata h
    let pre := m.preexec
    let table := g.copyTable h
    let [(readA, writeA), (readB, writeB)] := table.pairs | return false
    let firstSlot := fun i => i == readA || i == writeB
    let span : Vertex pre → Bmc.SameLoc.Span := fun i =>
      if firstSlot i then ⟨⟨100⟩, ⟨103⟩⟩ else ⟨⟨108⟩, ⟨111⟩⟩
    let sites : Sites (ids pre).length := fun i => some ⟨.int, (span i).base.index, -128, 127⟩
    let some loc := Bmc.SameLoc.build (fun i => (m.entry i).form.kind) span | return false
    let x := onPreexec m () (fun i => .ordinary (if i == readA || i == writeA then 1 else 2)) loc
      ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩
    let choices : Bmc.WitnessSmt.Choices (ids pre).length :=
      ⟨fun i => if i == readA then writeB else writeA, fun i => i.val + 1⟩
    let terms : Inputs (ids pre).length :=
      ⟨fun i => .bool (x.active i), fun i => .bool (i == readA || i == readB),
        fun i => .bool (i == writeA || i == writeB),
        fun i => .var (if i == readA then "val_ra" else "val_rb"),
        fun i => .var (if i == writeA then "val_wa" else "val_wb")⟩
    let Γ := Bmc.WitnessSmt.declarations (ids pre).length ++
      [ ("val_ra", .int), ("val_wa", .int), ("val_rb", .int), ("val_wb", .int) ]
    let assignment := fun (ra wa rb wb : Int) (s : String) =>
      match s with
      | "val_ra" => Val.int ra
      | "val_wa" => .int wa
      | "val_rb" => .int rb
      | "val_wb" => .int wb
      | _ => Bmc.WitnessSmt.encode choices s
    let valid := fun (ρ : Model) (ts : List Term) => ts.all (fun t => t.eval Γ ρ == some (.bool true))
    let rf := rfAssertions sites x terms
    let copy := assertions table terms
    let run := fun ra wa rb wb =>
      let ρ := assignment ra wa rb wb
      (valid ρ rf, valid ρ copy)
    let good := assignment (-7) (-7) (-7) (-7)
    let offset := fun i => if i == writeB then some ⟨.int, 101, -128, 127⟩ else sites i
    let unspecified := { x with value := { x.value with wholeWriteUnspecified := fun i => i == writeB } }
    return choices.rf readA != writeA && choices.rf readB != writeB && pre.data.isEmpty &&
      (Γ.all fun d => (good d.1).hasSort d.2) && run (-7) (-7) (-7) (-7) == (true, true) &&
      run (-8) (-8) (-7) (-7) == (false, true) && run (-8) (-7) (-7) (-8) == (true, false) &&
      run (-129) (-129) (-129) (-129) == (false, true) &&
      !(valid good (rfAssertions offset x terms)) && !(valid good (rfAssertions sites unspecified terms))

#guard symbolicRfAndCopy

end Silmaril.Tests.Cerberus.BmcCoreCopySmt
