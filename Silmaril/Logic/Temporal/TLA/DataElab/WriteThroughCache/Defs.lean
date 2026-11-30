module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs

namespace Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache

open Resolution Data.Tagged

universe u

local macro "resolve_numeric" : tactic => `(tactic|
  simp [Sequences.parsedOperatorAt, Sequences.parsedLenId, Sequences.parsedNumericAt,
    Sequences.naturalsId, Sequences.sequencesId, Sequences.revision, List.lookup])

@[expose] public section

def moduleId : ModuleId := "WriteThroughCache"

def coordinate (i : Nat) : BindingId := .declared ⟨moduleId, [.unit 0, .member i]⟩
abbrev wmem := coordinate 0
abbrev ctl := coordinate 1
abbrev buf := coordinate 2
abbrev cache := coordinate 3
abbrev memQ := coordinate 4

def memInt : BindingId := .declared ⟨"MemoryInterface", [.unit 0, .member 0]⟩
def interfaceConstant (i : Nat) : BindingId := .declared ⟨"MemoryInterface", [.unit 1, .member i]⟩
abbrev proc := interfaceConstant 3
abbrev val := interfaceConstant 5
def qLen : BindingId := .declared ⟨moduleId, [.unit 1, .member 0]⟩

/-- Abstract MemoryInterface operators in the original graph. The enqueue
branches do not call them. -/
def interfaceSignature : ExternalSignature := fun id =>
  if id = interfaceConstant 0 ∨ id = interfaceConstant 1 then some 4 else none

abbrev Signature := Sequences.parsedSignature interfaceSignature
abbrev SourceTerm := Term Signature .collections

/-- The primitive calls in the expanded sequence bodies resolve to the pinned
Naturals declarations, including those captured by Sequences' LOCAL INSTANCE. -/
def numeric (unit : Nat) (op : Tagged.NumericPrimitive)
    (found : Sequences.parsedOperatorAt (.declared ⟨Sequences.naturalsId, [.unit unit]⟩) =
      some (.inl op)) (args : List SourceTerm) : SourceTerm :=
  .external _ op.arity (Sequences.parsedSignature_eq interfaceSignature found) args


def interval (lo hi : SourceTerm) : SourceTerm := numeric 11 .interval (by resolve_numeric) [lo, hi]

/-- The expanded Len body keeps CHOOSE and the source domain test. -/
def lengthTerm (slot : Nat) (queue : SourceTerm) : SourceTerm :=
  .choose slot (some (numeric 0 .naturals (by resolve_numeric) []))
    (.eq false (.graphDomain rfl queue) (interval (.numeral 1) (.witness slot)))

end

private def processor : SourceTerm := .witness 0
private def request : SourceTerm := .index rfl (.flexible buf) processor
private def field (name : String) : SourceTerm := .index rfl request (.string rfl name)
private def queue : SourceTerm := .flexible memQ

/-- Append expands through the original Sequences concatenation constructor.
The four Len occurrences keep their distinct slots in the enclosing action. -/
public def appendTerm (slot : Nat) : SourceTerm :=
  let source : Site := ⟨Sequences.sequencesId, [.unit 3, .body]⟩
  let key := Term.witness (slot + 2)
  let singleton : SourceTerm := .tuple rfl [.tuple rfl [processor, request]]
  .function rfl source (.declared (source.child (.bound 0) |>.child (.binder 0))) (slot + 2)
    (interval (.numeral 1) (numeric 1 .add (by resolve_numeric)
      [lengthTerm slot queue, lengthTerm (slot + 1) singleton]))
    (.ite (numeric 7 .le (by resolve_numeric) [key, lengthTerm (slot + 3) queue])
      (.index rfl queue key)
      (.index rfl singleton (numeric 2 .sub (by resolve_numeric) [key, lengthTerm (slot + 4) queue])))

private def readyRequest (op : String) : SourceTerm :=
  .logic .and (.eq false (.index rfl (.flexible ctl) processor) (.string rfl "busy"))
    (.eq false (field "op") (.string rfl op))

private def noValTerm (slot : Nat) : SourceTerm :=
  .choose slot none (.mem true (.witness slot) (.rigid val))

/-- The original strict queue-capacity guard. -/
public def capacityTerm (slot : Nat) : SourceTerm :=
  numeric 5 .lt (by resolve_numeric) [lengthTerm slot queue, .rigid qLen]

private def updateTerm (root key value : SourceTerm) (oldSlot : Nat) : SourceTerm :=
  .except rfl root [(oldSlot, [key], value)]

private def assignment (body : Site) (index : Nat) (id : BindingId) (rhs : SourceTerm) : SourceTerm :=
  .eq false (.prime (body.child (.operand index) |>.child (.operand 0)) (.flexible id)) rhs

private def frame (body : Site) (index : Nat) (ids : List BindingId) : SourceTerm :=
  let tuple := Term.tuple rfl (ids.map .flexible)
  .eq false (.prime (body.child (.operand index)) tuple) tuple

/-- RdMiss expanded in the original Next processor scope, with p in slot 0. -/
public def rdMissTerm : SourceTerm :=
  let body : Site := ⟨moduleId, [.unit 9, .body]⟩
  .junction .conjunction [
    readyRequest "Rd",
    .eq false (.index rfl (.index rfl (.flexible cache) processor) (field "adr")) (noValTerm 5),
    capacityTerm 6,
    assignment body 3 memQ (appendTerm 7),
    assignment body 4 ctl (updateTerm (.flexible ctl) processor (.string rfl "waiting") 12),
    frame body 5 [memInt, wmem, buf, cache]]

private def writeCacheTerm (source : Site) : SourceTerm :=
  let q := Term.witness 17
  let line := Term.index rfl (.flexible cache) q
  .function rfl source (.declared (source.child (.bound 0) |>.child (.binder 0))) 17 (.rigid proc)
    (.ite (.logic .or (.eq false processor q) (.eq true (.index rfl line (field "adr")) (noValTerm 18)))
      (updateTerm line (field "adr") (field "val") 19) line)

/-- DoWr expanded in Next, with the original LET request captured from buf[p]. -/
public def doWrTerm : SourceTerm :=
  let body : Site := ⟨moduleId, [.unit 11, .body, .body]⟩
  .junction .conjunction [
    readyRequest "Wr",
    capacityTerm 16,
    assignment body 2 cache (writeCacheTerm (body.child (.operand 2) |>.child (.operand 1))),
    assignment body 3 memQ (appendTerm 20),
    assignment body 4 buf (updateTerm (.flexible buf) processor (noValTerm 26) 25),
    assignment body 5 ctl (updateTerm (.flexible ctl) processor (.string rfl "done") 27),
    frame body 6 [memInt, wmem]]

@[expose] public section

/-- Evaluate collection terms in the pinned numeric profile and the caller's
tagged policies, rigid valuation, and abstract interface interpretation. -/
noncomputable def eval (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (seq : SequencePolicy.{u}) (external : ExternalInterpretation Value.{u} interfaceSignature)
    (ρ : BindingId → Value.{u}) (s t : BindingId → Value.{u}) (w : Nat → Value.{u})
    (term : SourceTerm) : Value.{u} :=
  term.eval (policy.collectionOperations invalid) policy.booleans
    (Sequences.parsedExternal policy seq external) ⟨ρ, s⟩ w t

/-- The original MemoryInterface choice of a value outside Val. -/
noncomputable def noVal (policy : Tagged.Policy.{u}) (ρ : BindingId → Value.{u}) : Value.{u} :=
  policy.choice.choose (fun v => ¬ v.mem (ρ val))

/-- The cache update from DoWr, expressed using the tagged function
constructor. It updates the writer and every processor with a cached value. -/
noncomputable def writeCache (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (ρ : BindingId → Value.{u}) (s : BindingId → Value.{u}) (p request : Value.{u}) : Value.{u} := by
  classical
  let read := Value.apply policy.numeric
  let address := read request (.string "adr")
  exact (policy.collectionOperations invalid).function (ρ proc) fun q =>
    let line := read (s cache) q
    if p = q ∨ read line address ≠ noVal policy ρ then
      line.update policy.numeric address (read request (.string "val"))
    else line

noncomputable def rdMissStep (policy : Tagged.Policy.{u}) (seq : SequencePolicy.{u})
    (ρ : BindingId → Value.{u}) (s t : BindingId → Value.{u}) (p : Value.{u})
    (entries : List Value.{u}) (limit : Int) : Prop :=
  let read := Value.apply policy.numeric
  let request := read (s buf) p
  read (s ctl) p = .string "busy" ∧
    read request (.string "op") = .string "Rd" ∧
    read (read (s cache) p) (read request (.string "adr")) = noVal policy ρ ∧
    (entries.length : Int) < limit ∧
    t memQ = (s memQ).append seq (.tuple [p, request]) ∧
    t ctl = (s ctl).update policy.numeric p (.string "waiting") ∧
    t memInt = s memInt ∧ t wmem = s wmem ∧ t buf = s buf ∧ t cache = s cache

noncomputable def doWrStep (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (seq : SequencePolicy.{u}) (ρ : BindingId → Value.{u}) (s t : BindingId → Value.{u}) (p : Value.{u})
    (entries : List Value.{u}) (limit : Int) : Prop :=
  let read := Value.apply policy.numeric
  let request := read (s buf) p
  read (s ctl) p = .string "busy" ∧
    read request (.string "op") = .string "Wr" ∧
    (entries.length : Int) < limit ∧
    t cache = writeCache policy invalid ρ s p request ∧
    t memQ = (s memQ).append seq (.tuple [p, request]) ∧
    t buf = (s buf).update policy.numeric p (noVal policy ρ) ∧
    t ctl = (s ctl).update policy.numeric p (.string "done") ∧
    t memInt = s memInt ∧ t wmem = s wmem

end
end Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache
