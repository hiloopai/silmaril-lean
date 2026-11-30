module

import Silmaril.Semantics.GraphFootprint.Thms
import Silmaril.Semantics.CallDominance.Thms

namespace Silmaril.Semantics.GraphFootprint.Examples

open Region.Tree (LabelCover SegCFG TreeRow)

private def permitAll {Receipt : Type} : Footprint.ResolutionPolicy String Unit Unit Receipt :=
  ⟨fun _ _ _ => True, fun _ _ _ _ _ => True⟩

private def cfgExit : CFG.Exit Nat := ⟨"branch", "next", 10, [0, 1]⟩
private def cfgTail : CFG.Exit Nat := ⟨"return", "return", 11, [1]⟩
private def cfgEntry : CFG.Entry Nat := ⟨"handler", "next", 2⟩

private def cfgLeft : CFG.Topology Nat Unit :=
  ⟨[0, 1], [], [cfgExit, cfgTail], [⟨"start", "start", 0⟩], [(0, 1)], []⟩

private def cfgRight : CFG.Topology Nat Unit := ⟨[2], [], [], [cfgEntry], [], []⟩

private def cfgWitness : Witness CFG.ports CFG.Valid cfgLeft cfgRight where
  joined := (Footprint.Rows.join? CFG.Valid cfgLeft cfgRight).get (by decide)
  bindings := [(cfgExit, cfgEntry)]
  names := by decide
  singleUse := by decide
  selects := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨by decide, by decide, rfl, trivial⟩
  checked := by decide

private theorem cfg_linked : ((cfgLeft, cfgRight), cfgWitness.output) ∈ link CFG.ports CFG.Valid permitAll () () () :=
  (link_iff _).mpr ⟨cfgWitness, rfl, fun _ h => cfgWitness.resolution h trivial trivial⟩

/-- Both incoming arcs are redirected, the consumed exit and entry disappear,
and the unrelated return remains. -/
private theorem cfg_port_delta : cfgWitness.output.wires = [(0, 1), (0, 2), (1, 2)] ∧
    cfgWitness.output.requirements = [cfgTail] ∧
    cfgWitness.output.exports = [⟨"start", "start", 0⟩] := ⟨rfl, rfl, rfl⟩

private def cfgTree : TreeRow (Fin 3) Unit Nat :=
  ⟨0, {11}, ⟨⟨0, fun v => if v = 0 then none else some 0⟩,
    fun v => .segment () (some v.val)⟩⟩

private theorem cfgTree_rooted : cfgTree.body.shape.Rooted := by
  refine ⟨rfl, fun v => ?_⟩
  by_cases root : v = 0
  · subst v
    exact .refl
  · exact .single (by simp [Region.Tree.Shape.Child, cfgTree, root])

private theorem cfgCover : LabelCover cfgTree (CFG.flat cfgWitness.output 0) := by
  refine ⟨rfl, ?_, ?_, CFG.flat_sourceClosed cfgWitness.checked 0⟩
  · ext label
    change label = 11 ↔ ∃ p ∈ [cfgTail], p.label = label
    simp [cfgTail, eq_comm]
  · ext label
    change (∃ v : Fin 3, some v.val = some label) ↔ label ∈ [0, 1, 2]
    simp only [Option.some.injEq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, rfl⟩
      have := v.isLt
      omega
    · intro h
      exact ⟨⟨label, by omega⟩, rfl⟩

private theorem cfg_tree_exact : cfgTree.body.shape.Rooted ∧
    (SegCFG.lift cfgTree (CFG.flat cfgWitness.output 0)).flatten = CFG.flat cfgWitness.output 0 :=
  ⟨cfgTree_rooted, CFG.flatten_lift _ _ _ cfgCover⟩

open CallComponent (Import Entry)

private def callImport : Import Bool Nat := ⟨"call", (false, 0), some true⟩
private def openImport : Import Bool Nat := ⟨"open", (false, 1), none⟩
private def scopedEntry : Entry Bool Nat := ⟨"callee", true, some (false, 0)⟩
private def callerEntry : Entry Bool Nat := ⟨"caller", false, none⟩
private def ambientEntry : Entry Bool Nat := ⟨"ambient", true, none⟩

private def callLeft : CallGraph.Topology Bool Nat Unit :=
  ⟨[false], [], [callImport, openImport], [callerEntry], [], []⟩

private def callRight : CallGraph.Topology Bool Nat Unit :=
  ⟨[true], [], [], [scopedEntry, ambientEntry], [], []⟩

private def callPorts := CallGraph.ports (fun _ : Import Bool Nat => "api")
  (fun _ : Entry Bool Nat => "api")

private def callWitness : Witness callPorts CallGraph.Valid callLeft callRight where
  joined := (Footprint.Rows.join? CallGraph.Valid callLeft callRight).get (by decide)
  bindings := [(callImport, scopedEntry)]
  names := by decide
  singleUse := by decide
  selects := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨by decide, by decide, rfl, rfl, .inr rfl⟩
  checked := by decide

private theorem calls_linked : ((callLeft, callRight), callWitness.output) ∈
    link callPorts CallGraph.Valid permitAll () () () :=
  (link_iff _).mpr ⟨callWitness, rfl, fun _ h => callWitness.resolution h trivial trivial⟩

private theorem call_port_delta : callWitness.output.requirements = [openImport] ∧
    callWitness.output.exports = [callerEntry, ambientEntry] ∧
    callWitness.output.wires = [((false, 0), true)] := ⟨rfl, rfl, rfl⟩

private theorem call_installed : CallGraph.installed callWitness.output false true :=
  ⟨0, by decide⟩

/-- The retained open import adds a potential self-edge at the caller. -/
private theorem open_call_contributes :
    (CallGraph.graph callWitness.output (fun _ => ())).Potential false false ∧
      ¬CallGraph.installed callWitness.output false false := by
  refine ⟨(CallGraph.potential_iff _ _ _ _).mpr
    ⟨by decide, by decide, .inr ⟨openImport, by decide, rfl, .inr rfl⟩⟩, ?_⟩
  rintro ⟨site, listed⟩
  simp [call_port_delta.2.2] at listed

private def calls : Option Bool → Option Bool → Prop :=
  CallDominance.withRoot (CallGraph.graph callWitness.output (fun _ => ())).Potential
    (CallGraph.entrances callWitness.output)
private def callParent : Option Bool → Option (Option Bool)
  | none => none
  | some _ => some none

private theorem ambient (f : Bool) : calls none (some f) := by
  cases f
  · exact ⟨callerEntry, by decide, rfl⟩
  · exact ⟨ambientEntry, by decide, rfl⟩

private theorem ancestor_iff (a c : Option Bool) :
    CallDominance.Ancestor callParent a c ↔ a = none ∧ c.isSome = true := by
  constructor
  · intro path
    induction path with
    | @single dst step => cases dst <;> simp_all [callParent]
    | @tail middle dst _ step ih =>
      cases dst <;> simp_all [callParent]
  · rintro ⟨rfl, h⟩
    cases c
    · cases h
    · exact .single rfl

/-- The two ambient entries admit direct paths from the fresh root. The
installed call therefore adds no strict dominator below the root. -/
private theorem call_tree_exact : CallDominance.DominatorTree calls none callParent := by
  intro a c
  rw [ancestor_iff]
  cases c with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, and_false, false_iff]
    rintro ⟨dom, distinct⟩
    exact distinct (List.mem_singleton.mp (dom.2 [none] .nil))
  | some f =>
    simp only [Option.isSome_some, and_true]
    constructor
    · rintro rfl
      exact ⟨⟨.single (ambient f), fun _ path => path.source_mem⟩, by simp⟩
    · rintro ⟨dom, distinct⟩
      have live : a ∈ [none, some f] := dom.2 _ (.cons (ambient f) .nil)
      exact (List.mem_cons.mp live).elim id (fun h => (distinct (List.mem_singleton.mp h)).elim)

end Silmaril.Semantics.GraphFootprint.Examples
