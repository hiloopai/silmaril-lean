module

public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate.Coverage
import Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate.Binding

@[expose] public section

namespace Silmaril.Cerberus.Bmc.DirectScalarCandidate

open Silmaril.Cerberus.Core
open CoreVariadic Preexec PreexecCat ScalarRfSmt

variable {σ : Type} {M : MemoryModel} {a : Type} {keys : CoreDirectData.InputKeys} {e : E M a}

theorem compile_rejects_iff : compile σ keys e = none ↔ generateDirect (σ := σ) keys e = none := by
  simp only [compile]
  split <;> simp_all

/-- Store coverage retaining the original sequence pattern, not just its key. -/
theorem Profile.named_store_coverage (p : Profile σ keys e) (r : Vertex p.metadata.preexec)
    (hk : (p.metadata.entry r).form.kind = .store) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ ∃ o ∈ occurrences [] e,
      CoreActionMetadata.Classifies (pathId o.1) o.2 (p.metadata.entry r) ∧
      ∃ src ∈ occurrences [] e,
        NamedStoreMotif keys (sequenceSites [] e) src o (actionId p.metadata.preexec l, actionId p.metadata.preexec r) :=
  Proofs.Cerberus.Bmc.DirectScalarCandidate.named_store_coverage p.generated p.checked r hk

/-- Every store vertex, even if inactive or not ordered after its load by
ordinary `po`, has an actual source RHS and a pair in the raw copy table. -/
theorem Profile.store_coverage (p : Profile σ keys e) (r : Vertex p.metadata.preexec)
    (hk : (p.metadata.entry r).form.kind = .store) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ ∃ o ∈ occurrences [] e,
      CoreActionMetadata.Classifies (pathId o.1) o.2 (p.metadata.entry r) ∧
      ∃ src ∈ occurrences [] e,
        StoreMotif keys src o (actionId p.metadata.preexec l, actionId p.metadata.preexec r) := by
  obtain ⟨l, hl, o, ho, hc, src, hs, q, _, s, x, y, _, hm⟩ := p.named_store_coverage r hk
  exact ⟨l, hl, o, ho, hc, src, hs, q, s, x, y, hm⟩

/-- An active generated store takes its specified payload from its motif
load, regardless of which store the RF selector chose for that load. -/
theorem Profile.active_store_copy (p : Profile σ keys e) (v : σ) (obs : Inputs p)
    (values : ScalarValues (ids p.metadata.preexec).length) (r : Vertex p.metadata.preexec)
    (hk : (p.metadata.entry r).form.kind = .store) (ha : (p.fixed v obs).active r = true)
    (hc : values.Copies (p.fixed v obs).active p.table.pairs) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ (p.fixed v obs).active l = true ∧
      ∃ z, values.readResult l = some z ∧ values.storePayload r = some z := by
  obtain ⟨l, hl, _⟩ := p.store_coverage r hk
  exact ⟨l, hl, hc (l, r) hl ha⟩

/-- Typed bounded satisfiability on the actual generated carrier. No
additional constant-store obligations are needed: the strict profile has
none, and the raw copy obligations cover all of its stores. -/
theorem Profile.sat_iff (p : Profile σ keys e) (v : σ) (obs : Inputs p) : (p.script v obs).Sat ↔
    ∃ (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
      (values : ScalarValues (ids p.metadata.preexec).length),
      WitnessSmt.Passes (decodedFixed obs.sites (p.fixed v obs) values) w ∧
        values.Copies (p.fixed v obs).active p.table.pairs :=
  ScalarRfScript.sat_iff p.table v obs.sites (p.fixed v obs) rfl

theorem Profile.wellFormed (p : Profile σ keys e) (v : σ) (obs : Inputs p) :
    (p.script v obs).wellFormed = true := ScalarRfScript.script_wellFormed p.table obs.sites (p.fixed v obs)

theorem Profile.wellSorted (p : Profile σ keys e) (v : σ) (obs : Inputs p) :
    (p.script v obs).wellSorted = true := ScalarRfScript.script_wellSorted p.table obs.sites (p.fixed v obs)

open Core.Dynamics

/-- A same-key reference sees the new result regardless of its display name
or the previous binding; a different key keeps its incoming lookup. -/
theorem named_lookup (s t : Sym) (z : Int) (env : Env) :
    (extendEnv [(s, specifiedInt z)] env).lookup t =
      if t.key = s.key then some (specifiedInt z) else env.lookup t :=
  Proofs.Cerberus.Bmc.DirectScalarCandidate.named_lookup s t z env

/-- A direct link evaluates its immediate store RHS after matching a specified
integer at the actual result pattern. This does not evaluate the load. -/
theorem bound_store_rhs {s : Sym} {x y : E Codec.wireModel a} (hl : CoreDirectData.Link keys s x y)
    {p : CoreAdapter.Path} {act : CoreStoreValue.StoreSyntax a} (hr : (p, act) ∈ occurrences p y)
    (ann : List Annot) (file : Program) (env : Env) (z : Int) :
    BoundOperand (.mk ann (.base (some s, .loaded .integer))) file env act z :=
  Proofs.Cerberus.Bmc.DirectScalarCandidate.store_after_bind hl hr ann file env z

/-- Evaluate the actual covered store operand with a supplied load result.
The only dynamics translation here is #8085's operand erasure. -/
theorem NamedStoreMotif.boundOperand {src dst : Occurrence Codec.wireModel a}
    {sites : List (SeqSite Codec.wireModel a)} {edge : ActionId × ActionId}
    (h : NamedStoreMotif keys sites src dst edge) (file : Program) (env : Env) (z : Int) :
    ∃ (q : CoreAdapter.Path) (pat : Pattern Sym) (x y : E Codec.wireModel a),
      (q, pat, x, y) ∈ sites ∧ dst ∈ occurrences (CoreAdapter.child q 1) y ∧
      BoundOperand pat file env dst.2 z := by
  obtain ⟨q, ann, s, x, y, hs, hl, _, _, hr, hpath, _⟩ := h
  refine ⟨q, _, x, y, hs, hr, ?_⟩
  exact Proofs.Cerberus.Bmc.DirectScalarCandidate.store_after_bind hl
    (show (CoreAdapter.child q 1, dst.2) ∈ _ by rw [← hpath] at hr ⊢; exact hr) ann file env z

/-- Identify the candidate payload of an active store with its actual Core
RHS evaluated after binding the supplied observation of its motif load.
This makes no assertion about where that observation or incoming environment
came from and executes neither the load nor the store. -/
theorem Profile.active_store_evaluates {e : E Codec.wireModel a} (p : Profile σ keys e)
    (v : σ) (obs : Inputs p) (values : ScalarValues (ids p.metadata.preexec).length)
    (r : Vertex p.metadata.preexec) (hk : (p.metadata.entry r).form.kind = .store)
    (ha : (p.fixed v obs).active r = true) (hc : values.Copies (p.fixed v obs).active p.table.pairs)
    (file : Program) (env : Env) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ (p.fixed v obs).active l = true ∧
      ∃ z, values.readResult l = some z ∧ values.storePayload r = some z ∧
      ∃ dst ∈ occurrences [] e, CoreActionMetadata.Classifies (pathId dst.1) dst.2 (p.metadata.entry r) ∧
      ∃ (q : CoreAdapter.Path) (pat : Pattern Sym) (x y : E Codec.wireModel a),
        (q, pat, x, y) ∈ sequenceSites [] e ∧ dst ∈ occurrences (CoreAdapter.child q 1) y ∧
        BoundOperand pat file env dst.2 z := by
  obtain ⟨l, hl, dst, hd, hclass, src, _, hm⟩ := p.named_store_coverage r hk
  obtain ⟨hal, z, hz, hv⟩ := hc (l, r) hl ha
  exact ⟨l, hl, hal, z, hz, hv, dst, hd, hclass, hm.boundOperand file env z⟩

end Silmaril.Cerberus.Bmc.DirectScalarCandidate
