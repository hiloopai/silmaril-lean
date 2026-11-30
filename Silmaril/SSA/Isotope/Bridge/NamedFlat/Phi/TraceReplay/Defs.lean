module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Phi.SourceTyping.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Phi.SourceReadback.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Erasure.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Replay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Reverse.Flat.Fragment.Thms

/-! # Checked conventional φ sources at structural ordered trace interfaces -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay

open CategoryTheory
open Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.CFG.Cyclic
open LambdaSSA (FiniteCFG)
open LambdaSSA.Acyclic
open LambdaSSA.Acyclic (contextMap)
open LambdaSSA.Semantics.Categorical (ctxObj labelObj packLabel)
open LambdaSSA.Semantics.Interaction (Transfer)
open Silmaril.Isotope.Institution.Acyclic.Captured (RankedEntry RankedEquation denoteRanked)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution (sig traceRegionModel)
open LetIter.Semantics.Categorical (boundEnv)
open LetSeq.StraightLine.Structural (Trace)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes)
open NamedFlat.Phi.SourceTyping (external forwardTypes internal lifted)
open NamedFlat.Phi.SourceReadback (recount)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Semantics.NondeterministicTrace (Finite)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]
  {V K : Type} [DecidableEq V] [DecidableEq K]
  {n : Nat} {β : BoundCtx (Ty Empty) n} {exits : List (Option K)} {exitType : Option K → Ty Empty}

local notation "J" => traceJ (α := Empty) (Φ := Φ)
local notation "T" => traceTypes Empty

/-- The conventional graph and its original checks. Types and captures
stay at the supplied native interface. -/
structure Source (Φ : Type) [LetCase.Structural.Finite.Signature Φ]
    (V K : Type) [DecidableEq V] [DecidableEq K]
    {n : Nat} (β : BoundCtx (Ty Empty) n) (exits : List (Option K)) (exitType : Option K → Ty Empty) where
  graph : Phi.Graph V K Φ
  inputs : List V
  arrivals : Phi.GlobalSSA.Certificate V K
  rank : K → Nat
  types : V → Ty Empty
  captures : Fin n → Option (Phi.Forward.Name V K)
  distinct : Function.Injective captures
  inScope : Phi.OrderedExits.check graph exits inputs arrivals = true
  claimed : Phi.Forward.claimed graph arrivals = true
  acyclic : Phi.Forward.ranked graph rank = true
  plain : NamedFlat.Phi.plain graph = true
  covered : ∀ z ∈ inputs, ∃ i, captures i = some (Sum.inl z)
  certified : NamedFlat.Phi.SourceTyping.certified graph types exitType = true
  declared : ∀ i, β.get i = lifted (forwardTypes types) (captures i)

def Source.normalized (s : Source Φ V K β exits exitType) :=
  Phi.Forward.forward s.graph (Phi.Forward.infer s.graph exits s.inputs)

/-- The existing typed packer on the literal inferred forwarding table. -/
def Source.pack (s : Source Φ V K β exits exitType) :=
  NamedFlat.compileTyped (Phi.OrderedExits.lower s.normalized) exits s.captures β
    (internal s.normalized (forwardTypes s.types)) (external exits exitType)

local notation "L" => List.ofFn (external exits exitType)

/-- The exact successful typed packing and the checks required by the
existing delimited flat-to-ranked construction. -/
structure Checked (s : Source Φ V K β exits exitType) where
  flat : {g : FiniteCFG Φ (Versioning.compile (Phi.OrderedExits.lower s.normalized)).blocks.length
      exits.length n // NamedFlat.compile (Phi.OrderedExits.lower s.normalized) exits s.captures =
      some g ∧ g.HasType β (internal s.normalized (forwardTypes s.types)) (external exits exitType)}
  packed : s.pack = some flat
  size : Nat
  count : (Versioning.compile (Phi.OrderedExits.lower s.normalized)).blocks.length = size + 1
  shape : FlatLetCase.delimitedShape (recount count flat.val) = true
  ranked : LambdaSSA.Acyclic.Positional.Rank.check (FlatLetCase.localTargets (recount count flat.val)) = true

/-- The literal ranked construction on the successfully packed flat code. -/
noncomputable def Checked.witness {s : Source Φ V K β exits exitType} (c : Checked s) :
    FlatLetCase.Witness (recount c.count c.flat.val) β
      (fun i => internal s.normalized (forwardTypes s.types) (Fin.cast c.count.symm i))
      (external exits exitType) :=
  (FlatLetCase.witness_nonempty (NamedFlat.Phi.SourceReadback.recount_typed c.count c.flat.property.2)).some

noncomputable def Checked.entry {s : Source Φ V K β exits exitType} (c : Checked s) :
    RankedEntry Φ β L :=
  let delimited := c.witness.delimited_of_shape c.shape
  RankedEntry.ofCheckedTable
    (c.witness.checkedTable delimited (c.witness.table_check delimited c.ranked))

/-- The literal ranked-to-finite-exit lowering of the checked packer result. -/
noncomputable def Checked.lowered {s : Source Φ V K β exits exitType} (a : Checked s) :
    LambdaSSA.Region Φ :=
  (a.entry.toFiniteExit (P := sig Φ)).toSSA

/-- Both checked endpoints retain the original input context and ordered
exit types, including repeated types in different positions. -/
noncomputable def equation {s t : Source Φ V K β exits exitType} (a : Checked s) (b : Checked t) :
    RankedEquation (sig Φ) :=
  ⟨⟨n, β, L⟩, a.entry, b.entry⟩

abbrev Atoms := (fun _ : Empty => Nat)
abbrev Runtime := Silmaril.Isotope.Value (Sigma Atoms)

/-- A shape outside the typed interface supplies no finite result. -/
def failure {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {A : Type} : Trace Empty Φ A :=
  Finite.ofOutcomes ∅

/-- The structural trace requests at the same primitive argument and reply
types, with the conventional runner's runtime representation. -/
noncomputable def primitive (Φ : Type) [LetCase.Structural.Finite.Signature Φ]
    (f : Φ) (x : Runtime) : Trace Empty Φ Runtime := by
  classical
  exact if h : ∃ a, encodeValue Atoms (instrSrc f) a = x then
    (LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Φ)).eval f h.choose >>= fun y => pure (encodeValue Atoms (instrTrg f) y)
  else failure

/-- Read the exact input slots visible at the entry. -/
noncomputable def inputEnv (β : BoundCtx (Ty Empty) n) (input : ctxObj T β.toList) :
    LambdaSSA.Semantics.Env (Sigma Atoms) :=
  fun i => if h : i < n then
    encodeValue Atoms (β.get ⟨i, h⟩) (boundEnv (Ty.denote Atoms) (contextMap T β input).2 ⟨i, h⟩)
  else .unit

/-- Read captured registers using the packer's version-zero lookup order. -/
noncomputable def Source.store (s : Source Φ V K β exits exitType)
    (input : ctxObj T β.toList) (name : Option (Phi.Forward.Name V K)) : Runtime :=
  ((NamedFlat.first s.captures name).map (fun i => inputEnv β input i.val)).getD .unit

/-- Run the original conventional graph with predecessor snapshots.
Only the final label is converted to its position in the declared exits. -/
noncomputable def Source.orderedTrace (s : Source Φ V K β exits exitType)
    (input : ctxObj T β.toList) : Trace Empty Φ (Transfer (Sigma Atoms)) :=
  Phi.OrderedExits.run (erasureModel (primitive Φ) failure) s.graph (s.store input ∘ some ∘ Sum.inl) >>=
    fun p => pure (treeExitNumber exits p)

/-- The checked table's actual denotation in the finite ordered-trace model. -/
noncomputable def Checked.rankedArrow {s : Source Φ V K β exits exitType} (a : Checked s) :
    (J).obj (ctxObj T β.toList) ⟶ (J).obj (labelObj T L) :=
  denoteRanked J (traceRegionModel Φ) a.entry

/-- The ranked arrow observed through the faithful encoding of the ordered
exit coproduct. -/
noncomputable def Checked.rankedTrace {s : Source Φ V K β exits exitType} (a : Checked s)
    (input : ctxObj T β.toList) : Trace Empty Φ Runtime :=
  (show Trace Empty Φ (labelObj T L) from a.rankedArrow.of input) >>=
    fun result => pure (encodeValue Atoms (LambdaSSA.Region.packedExitType L) (packLabel T L result))

end Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay
