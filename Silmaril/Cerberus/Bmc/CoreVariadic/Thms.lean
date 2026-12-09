module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Cerberus.Bmc.CoreDirectFork.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Correctness
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Copy
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Data
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Scope

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreVariadic

open Core CoreAdapter CorePreexec Preexec

variable {σ a : Type} {M : MemoryModel}

theorem pathId_encoding (p : Path) : CoreOccurrenceIds.idOf (pathBits p) = some (pathId p) :=
  Proofs.Cerberus.Bmc.CoreVariadic.pathId_encoding p

/-- Full paths are injective without an arity bound. -/
theorem pathId_injective (p q : Path) (h : pathId p = pathId q) : p = q :=
  Proofs.Cerberus.Bmc.CoreVariadic.pathId_injective p q h

/-- The schedule visits each child at a fresh slot, always under the same saved parent. -/
theorem schedules_iff (parent n : ThreadId) (ps : List (Plan σ)) (l : Layout) :
    Schedules parent n ps l ↔ schedule parent n ps = l :=
  Proofs.Cerberus.Bmc.CoreVariadic.schedules_iff parent n ps l

/-- No tags are lost or reordered and the fresh parent keys form an exact interval. -/
theorem schedule_exact (ps : List (Plan σ)) (h : ∀ p ∈ ps, Plan.Lawful p) (t n : ThreadId) :
    let l := schedule t n ps
    l.tags.map Prod.fst = (ps.flatMap Plan.actions).map Preexec.Action.id ∧
    l.next = n + forkSlots ps ∧ l.parents.map Prod.fst = List.range' n (forkSlots ps) :=
  Proofs.Cerberus.Bmc.CoreVariadic.schedule_exact ps h t n

theorem lawful_par (ps : List (Plan σ)) (h : ∀ p ∈ ps, Plan.Lawful p) : (Plan.par ps).Lawful :=
  Proofs.Cerberus.Bmc.CoreVariadic.lawful_par ps h

/-- A complete positional receipt: exact source occurrences and static rows,
matching action/ID/tag enumerations, and exact fresh-thread consumption. -/
theorem lowers_exact (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : E M a) (r : Result σ)
    (h : Lowers ρ p e r) : Exact p e r :=
  Proofs.Cerberus.Bmc.CoreVariadic.lowers_exact ρ p e r h

theorem generate_exact (ρ : CoreGuard.Bindings Sym σ) (e : E M a) (g : Generated σ)
    (h : generate ρ e = some g) : Lowers ρ [] e g.val ∧ Exact [] e g.val :=
  Proofs.Cerberus.Bmc.CoreVariadic.generate_exact ρ e g h

/-- The local #8098 rule supplies exactly one pair with the variadic IDs,
and preserves source cleanliness at marked inputs. -/
theorem walk_direct_pair (inputs : CoreDirectData.InputKeys) (env : CoreDirectData.Taints)
    (s : Sym) (p : Path) (ann pann : List Annot) (x y : E M a) (mode : SeqMode)
    (hc : CoreDirectData.Clean inputs env) (hl : CoreDirectData.Link inputs s x y) :
    let src := pathId (child p 0)
    let dst := pathId (child p 1)
    let next := CoreDirectData.bindLoad env s src
    walkDirect env p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) =
      some (next, [(src, dst)]) ∧ CoreDirectData.Clean inputs next :=
  Proofs.Cerberus.Bmc.CoreVariadic.walk_direct_pair inputs env s p ann pann x y mode hc hl

/-- The structural checker accepts exactly the inductive closed fragment,
returning its ordered raw candidates. -/
theorem certify_closed_iff {inputs : CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges} :
    (certifyClosed inputs p e).map Subtype.val = some ds ↔ Closed inputs p e ds := by
  refine ⟨fun h => ?_, Proofs.Cerberus.Bmc.CoreVariadic.certify_closed_exact⟩
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact r.property

theorem Closed.data_unique {inputs : CoreDirectData.InputKeys} {p : Path} {e : E M a} {l r : Edges}
    (hl : Closed inputs p e l) (hr : Closed inputs p e r) : l = r :=
  Option.some.inj ((certify_closed_iff.mpr hl).symm.trans (certify_closed_iff.mpr hr))

/-- The scoped source walk preserves empty taint at both the marked pointer
keys and the in-scope Boolean keys, emitting exactly the receipt's raw data. -/
theorem ClosedAt.walk_exact {inputs : CoreDirectData.InputKeys} {bs : BoolKeys}
    {p : Path} {e : E M a} {ds : Edges} (h : ClosedAt inputs bs p e ds)
    (env : CoreDirectData.Taints) (hc : CoreDirectData.Clean inputs env) (hb : BoolClean bs env) :
    ∃ last, walkDirectAt bs env p e = some (last, ds) ∧ CoreDirectData.Clean inputs last ∧ BoolClean bs last :=
  Proofs.Cerberus.Bmc.CoreVariadic.closed_walk_exact_at h env hc hb

/-- For any incoming table clean on the marked inputs, the independent
source walk emits exactly the receipt's list and leaves those keys clean. -/
theorem Closed.walk_exact {inputs : CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) (env : CoreDirectData.Taints) (hc : CoreDirectData.Clean inputs env) :
    ∃ last, walkDirect env p e = some (last, ds) ∧ CoreDirectData.Clean inputs last :=
  Proofs.Cerberus.Bmc.CoreVariadic.closed_walk_exact h env hc

/-- Successful strict generation certifies both the original body layout
and the closed source dependency derivation, without reading a taint table. -/
theorem generate_direct_closed (inputs : CoreDirectData.InputKeys) (e : E M a) (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) :
    Lowers (fun _ => none) [] e g.val.body ∧ Closed inputs [] e g.val.data :=
  Proofs.Cerberus.Bmc.CoreVariadic.generate_direct_closed inputs e g h

/-- A checked strict body keeps its exact occurrence/layout receipt and uses
only the closed source walk's candidates, with the ordinary `po` filter. -/
theorem generate_direct_exact (inputs : CoreDirectData.InputKeys) (e : E M a) (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) :
    Lowers (fun _ => none) [] e g.val.body ∧ Exact [] e g.val.body ∧
    (∃ env, walkDirect (fun _ => []) [] e = some (env, g.val.data)) ∧
    g.val.preexec.addr = [] ∧ g.val.preexec.data = g.val.data.filter g.val.preexec.po.contains ∧
    g.val.preexec.ctrl = [] :=
  Proofs.Cerberus.Bmc.CoreVariadic.generate_direct_exact inputs e g h

theorem DirectGenerated.aligned (g : DirectGenerated σ) {e : E M a} (h : Exact [] e g.val.body) :
    signatures g.val.body.rows = (allActions g.val.preexec).map signature :=
  Proofs.Cerberus.Bmc.CoreVariadic.direct_aligned g h

/-- View the variadic receipt in the existing indexed metadata API. -/
def DirectGenerated.metadata {inputs : CoreDirectData.InputKeys} {e : E M a} (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) : CoreActionMetadata.Generated σ :=
  ⟨g.val.preexec, g.val.body.rows, g.aligned (generate_direct_exact _ _ _ h).2.1⟩

/-- Every raw motif endpoint is its corresponding load or store in the finite
carrier. It is immaterial whether its data edge survived `po`. -/
theorem DirectGenerated.copyEnds {inputs : CoreDirectData.InputKeys} {e : E M a} (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) : ∀ edge ∈ g.val.data, CopyEnds (g.metadata h) edge :=
  Proofs.Cerberus.Bmc.CoreVariadic.copy_ends _ g.property
    (generate_direct_closed _ _ _ h).2 (generate_direct_exact _ _ _ h).2.1.rows

open PreexecCat in
theorem copyIndex_ids (m : CoreActionMetadata.Generated σ) (raw : Edges) (h : ∀ pair ∈ raw, CopyEnds m pair) :
    (copyIndex m raw h).map (fun (l, r) => (actionId m.preexec l, actionId m.preexec r)) = raw :=
  Proofs.Cerberus.Bmc.CoreVariadic.copy_index_ids m raw h

open PreexecCat in
theorem copyIndex_kinds (m : CoreActionMetadata.Generated σ) (raw : Edges) (h : ∀ pair ∈ raw, CopyEnds m pair)
    (x : Vertex m.preexec × Vertex m.preexec) (hx : x ∈ copyIndex m raw h) :
    (m.entry x.1).form.kind = .load ∧ (m.entry x.2).form.kind = .store :=
  Proofs.Cerberus.Bmc.CoreVariadic.copy_index_kinds m raw h x hx

/-- Total reindexing of the raw receipt for any accepted direct profile. -/
def DirectGenerated.copyTable {inputs : CoreDirectData.InputKeys} {e : E M a} (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) : CopyTable (g.metadata h) g.val.data :=
  ⟨copyIndex _ _ (g.copyEnds h), copyIndex_ids _ _ _, copyIndex_kinds _ _ _⟩

theorem ScalarValues.checkCopies_iff {n : Nat} (values : ScalarValues n) (active : Fin n → Bool)
    (pairs : List (Fin n × Fin n)) : values.checkCopies active pairs = true ↔ values.Copies active pairs :=
  Proofs.Cerberus.Bmc.CoreVariadic.check_copies_iff values active pairs

open PreexecCat in
/-- The finite check is exact: every active store uses the same specified
integer as the result of its active motif load. No RF premise is involved. -/
theorem CopyTable.check_iff {m : CoreActionMetadata.Generated σ} {raw : Edges} (table : CopyTable m raw)
    (v : σ) (values : ScalarValues (ids m.preexec).length) :
    table.check v values = true ↔ values.Copies (fun i => activeB m.preexec v (actionId m.preexec i)) table.pairs :=
  values.checkCopies_iff _ _

/-- On binary parallel syntax without named effectful sequences, a variadic receipt entails the existing scope
derivation. This is a scope theorem, not equality between Preexec outputs. -/
theorem Lowers.toScoped {ρ : CoreGuard.Bindings Sym σ} {p : Path} {e : E M a} {r : Result σ}
    (h : Lowers ρ p e r) (hb : BinaryPar e) : ∃ t, ScopedBody.Scoped ρ e t :=
  Proofs.Cerberus.Bmc.CoreVariadic.to_scoped ρ p e r h hb

open Core.Dynamics in
/-- A checked variadic let uses the old RHS evaluation and pattern-match
agreement. Only the child receipt at slot 0 uses the extended environment. -/
theorem Lowers.let_rhs_sound {ρ : CoreGuard.Bindings Sym σ} {p : Path} {s : Sym} {ann pann : List Annot}
    {rhs : Pexpr Codec.wireModel BaseType Sym} {e : E Codec.wireModel a} {r : Result σ}
    (h : Lowers ρ p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) rhs e)) r) :
    ∃ (g : Guard σ) (rhs' : PE) (n : Nat),
      Lowers (CoreLet.extend ρ s g) (child p 0) e r ∧ CoreGuard.Lowers ρ rhs rhs' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) →
        evalUpdate ∅ fuel file rhs' env = .ok (boolean (g v)) ∧
        matchPattern (.mk pann (.base (some s, .boolean))) (boolean (g v)) = some [(s, boolean (g v))] ∧
        (∀ t b, CoreLet.extend ρ s g t = some b →
          (extendEnv [(s, boolean (g v))] env).lookup t = some (boolean (b v))) :=
  Proofs.Cerberus.Bmc.CoreVariadic.let_rhs_sound h

/-- Body-only plans have no initial vertices, and partitioning preserves action order. -/
theorem source_carrier (p : Plan σ) (deps : DependencyCandidates) :
    (p.sourceInput deps).build.initialActions = [] ∧ allActions (p.sourceInput deps).build = p.actions :=
  Proofs.Cerberus.Bmc.CoreVariadic.source_carrier p deps

/-- The raw sequence product precedes the two sub-orders. Weak mode reads
exported effective positives, which need not be the original syntax tags. -/
theorem seq_order_iff (mode : SeqMode) (drop : Option (Guard σ)) (l r : Plan σ) (i j : ActionId) :
    (i, j) ∈ (Plan.seq mode drop l r).order.order ↔
      (i ∈ l.sequenceSources mode ∧ j ∈ r.order.ids) ∨ (i, j) ∈ l.order.order ∨ (i, j) ∈ r.order.order :=
  Proofs.Cerberus.Bmc.CoreVariadic.seq_order_iff mode drop l r i j

/-- `Epar` does not generate a product between arms. -/
theorem par_order_iff (ps : List (Plan σ)) (i j : ActionId) :
    (i, j) ∈ (Plan.par ps).order.order ↔ ∃ p ∈ ps, (i, j) ∈ p.order.order :=
  Proofs.Cerberus.Bmc.CoreVariadic.par_order_iff ps i j

/-- Those promoted on the strong left escape into the next enclosing weak
sequence, even when their syntax polarity is negative. -/
theorem strong_effective (drop : Option (Guard σ)) (l r : Plan σ) :
    (Plan.seq .strong drop l r).sequenceSources .weak = l.order.ids ++ r.order.positive := rfl

theorem source_edges (p : Plan σ) (deps : DependencyCandidates) (i j : ActionId) :
    let s := p.sourceInput deps
    ((i, j) ∈ s.build.po ↔ (i, j) ∈ p.order.order ∧ s.threadOf i = s.threadOf j) ∧
    ((i, j) ∈ s.build.asw ↔ (i, j) ∈ p.order.order ∧
      (s.parent (s.threadOf i) = some (s.threadOf j) ∨ s.parent (s.threadOf j) = some (s.threadOf i))) :=
  Proofs.Cerberus.Bmc.CoreVariadic.source_edges p deps i j

/-- The binary embedding preserves the raw lists, guards, TIDs, and IDs. -/
theorem ofBinary_source (b : Body σ) (deps : DependencyCandidates) :
    (Plan.ofBinary b).sourceInput deps = b.sourceInput deps := rfl

theorem ofBinary_lawful (b : Body σ) : (Plan.ofBinary b).Lawful :=
  Proofs.Cerberus.Bmc.CoreVariadic.ofBinary_lawful b

theorem ofBinary_seq (mode : SeqMode) (drop : Guard σ) (l r : Body σ) :
    Plan.ofBinary (.seq mode drop l r) = Plan.seq mode (some drop) (Plan.ofBinary l) (Plan.ofBinary r) := rfl

theorem ofBinary_par (l r : Body σ) :
    Plan.ofBinary (.par l r) = Plan.par [Plan.ofBinary l, Plan.ofBinary r] :=
  Proofs.Cerberus.Bmc.CoreVariadic.ofBinary_par l r

/-- The prior direct fork's schedule is an instance of the variadic traversal. -/
theorem schedule_refines (parent next : ThreadId) (bs : List (Body σ)) :
    schedule parent next (bs.map Plan.ofBinary) = CoreDirectFork.schedule parent next bs :=
  Proofs.Cerberus.Bmc.CoreVariadic.schedule_refines parent next bs

/-- Reuse the prior direct fork's leaf IDs: no renumbering is needed for this
refinement of the plan algebra, including its raw `SourceInput`. -/
theorem direct_source_refines (r : CoreDirectFork.Raw σ) :
    (Plan.seq r.mode none (Plan.action r.prefixAction) (Plan.par (r.arms.map Plan.ofBinary))).sourceInput
      ⟨[], [], []⟩ = r.sourceInput :=
  Proofs.Cerberus.Bmc.CoreVariadic.direct_source_refines r

end Silmaril.Cerberus.Bmc.CoreVariadic
