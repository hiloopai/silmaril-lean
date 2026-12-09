module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI Iris.Std.PartialMap
open Iris.Std.LawfulPartialMap
open Iris.BI.BigSepM

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF] [CallResource.Resource GF]
variable {name calls : GName} {table : Table} {c : CallId}
variable {t s t' s' : Sparse.State}
local bi (IProp GF)

/-- The initializer works at any physical states, in particular the empty entry. -/
theorem init (calls : GName) (t s : Sparse.State) :
    ⊢ |==> ∃ name : GName, InterpAt (GF := GF) name calls ∅ t s := by
  have allocate : ⊢ |==> ∃ name : GName, Authority (GF := GF) name ∅ :=
    ghost_map_alloc_empty
  imod allocate with ⟨%name, auth⟩
  imodintro
  iexists name
  iunfold InterpAt
  iframe auth
  unfold Entries
  exact bigSepM_empty.mpr

omit [CallResource.Resource GF] in
/-- The persistent token agrees with the registry at its physical call ID. -/
theorem lookup :
    ⊢ Authority (GF := GF) name table -∗ Token name c -∗ ⌜get? table c = some ()⌝ := by
  unfold Authority Token
  exact ghost_map_lookup

/-- Register a live full empty call fragment and retain arbitrary framed resources. -/
theorem register (fresh : get? table c = none) (frame : IProp GF) :
    ⊢ InterpAt name calls table t s ∗ CallResource.Fragment calls c ∅ ∗ frame ==∗
      InterpAt name calls (Iris.Std.insert table c ()) t s ∗ Token name c ∗ frame := by
  iunfold InterpAt
  iintro ⟨⟨auth, entries⟩, call, frame⟩
  iunfold Authority at auth
  imod (ghost_map_insert_persist c () fresh) $$ auth with ⟨auth, #token⟩
  imodintro
  ihave auth : Authority name (Iris.Std.insert table c ()) $$ [auth]
  · iunfold Authority
    iexact auth
  ihave #token : Token name c $$ []
  · iunfold Token
    iexact token
  iframe auth token frame
  iunfold Entries at entries
  iunfold Entries
  iapply (bigSepM_insert fresh).mpr
  iframe entries token
  iunfold Status
  iright
  iexact call

/-- The physical call world and full fragment prove freshness for a live registration.
The call authority entry is retained. -/
theorem register_live {active : CallResource.Table} (frame : IProp GF) :
    ⊢ CallResource.World calls active t s ∗ InterpAt name calls table t s ∗
      CallResource.Fragment calls c ∅ ∗ frame ==∗
      CallResource.World calls active t s ∗ InterpAt name calls (Iris.Std.insert table c ()) t s ∗
      Token name c ∗ frame := by
  iintro ⟨world, registry, call, frame⟩
  cases found : get? table c with
  | none =>
    imod (register found frame) $$ [$registry $call $frame] with ⟨registry, token, frame⟩
    imodintro
    iframe world registry token frame
  | some entry =>
    cases entry
    iunfold CallResource.World at world
    icases world with ⟨%states, auth⟩
    icases CallResource.lookup $$ [$auth $call] with ⟨%existsCall, _, call⟩
    have live : c ∈ s.calls := states.2.live existsCall
    iunfold InterpAt at registry
    icases registry with ⟨_, entries⟩
    iunfold Entries at entries
    icases (bigSepM_delete found).mp $$ entries with ⟨⟨status, _⟩, _⟩
    iunfold Status at status
    icases status with (%dead | full)
    · exact (dead.2.1 live).elim
    · ihave %impossible := CallResource.exclusive $$ call full
      exact impossible.elim

private theorem dead_preserved (target : Preserves t t') (source : Preserves s s')
    (dead : Dead t s c) : Dead t' s' c := by
  obtain ⟨notT, notS, issuedT, issuedS⟩ := dead
  refine ⟨?_, ?_, Nat.lt_of_lt_of_le issuedT target.counter,
    Nat.lt_of_lt_of_le issuedS source.counter⟩
  · exact fun live => (target.live live).elim (fun le => Nat.not_le_of_gt issuedT le) notT
  · exact fun live => (source.live live).elim (fun le => Nat.not_le_of_gt issuedS le) notS

private theorem entry_preserved (target : Preserves t t') (source : Preserves s s') :
    (iprop(Status calls t s c ∗ Token name c) : IProp GF) ⊢
      Status calls t' s' c ∗ Token name c := by
  iintro ⟨status, token⟩
  iframe token
  iunfold Status at status
  iunfold Status
  icases status with (%dead | live)
  · ileft
    exact pure_intro (dead_preserved target source dead)
  · iright
    iexact live

/-- Transport all registry entries across a physical effect that preserves issued IDs. -/
theorem preserve (target : Preserves t t') (source : Preserves s s') :
    InterpAt (GF := GF) name calls table t s ⊢ InterpAt name calls table t' s' := by
  have entries : Entries (GF := GF) name calls table t s ⊢ Entries name calls table t' s' := by
    unfold Entries
    apply bigSepM_mono_of_forall
    intro k _
    exact entry_preserved (name := name) (calls := calls) (c := k) target source
  unfold InterpAt
  exact sep_mono_right entries

/-- Physical InitCall makes only the previously unissued counter live. -/
theorem init_call {pt ps : OpenCall.Program} {et es : Source.Expr}
    (target : Entry.Head pt .initCall t et t' []) (source : Entry.Head ps .initCall s es s' []) :
    InterpAt (GF := GF) name calls table t s ⊢ InterpAt name calls table t' s' := by
  have effect {p : OpenCall.Program} {before after : Sparse.State} {out : Source.Expr}
      (step : Entry.Head p .initCall before out after []) : after = Entry.initCall before := by
    cases step with
    | initCallIS => rfl
    | copyBind rule => cases rule
    | openCall rule => cases rule with | pure pureRule => cases pureRule
  have opened (st : Sparse.State) : Preserves st (Entry.initCall st) := by
    refine ⟨Nat.le_succ _, ?_⟩
    intro i h
    rcases List.mem_cons.mp h with same | old
    · subst i
      exact .inl (Nat.le_refl _)
    · exact .inr old
  rw [effect target, effect source]
  exact preserve (opened t) (opened s)

/-- Extract the registered linear fragment after physical close and put exact dead/issued
evidence in its place. The caller must use the fragment to delete the call-authority entry. -/
theorem take_closed (target : SuffixStep t (exit c) (.inl afterExit) t')
    (source : SuffixStep s (exit c) (.inl afterExit) s')
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) :
    ⊢ InterpAt (GF := GF) name calls table t s -∗ Token name c -∗
      CallResource.Fragment calls c ∅ ∗ InterpAt name calls table t' s' ∗ ⌜Dead t' s' c⌝ := by
  obtain ⟨_, _, targetBlocks, _, _, _, rfl⟩ := Example18.step_exit_iff.mp (suffix_step_exit_iff.mp target)
  obtain ⟨_, _, sourceBlocks, liveS, _, _, rfl⟩ := Example18.step_exit_iff.mp (suffix_step_exit_iff.mp source)
  have dead : Dead { t with blocks := targetBlocks, calls := t.calls.filter (· != c) }
      { s with blocks := sourceBlocks, calls := s.calls.filter (· != c) } c :=
    ⟨by simp, by simp, issuedT, issuedS⟩
  have preserveFilter (state : Sparse.State) (blocks : Sparse.Blocks) :
      Preserves state { state with blocks, calls := state.calls.filter (· != c) } :=
    ⟨Nat.le_refl _, fun h => .inr (List.mem_filter.mp h).1⟩
  iunfold InterpAt
  iintro ⟨auth, entries⟩ #token
  ihave %present := lookup $$ auth token
  iunfold Entries at entries
  iunfold Entries
  icases (bigSepM_delete present).mp $$ entries with ⟨⟨status, _⟩, rest⟩
  iunfold Status at status
  icases status with (%already | live)
  · exact (already.2.1 liveS).elim
  iframe live auth %dead
  iapply (bigSepM_delete present).mpr
  isplitr [rest]
  · iframe token
    iunfold Status
    ileft
    exact pure_intro dead
  · have framed : Entries (GF := GF) name calls (Iris.Std.delete table c) t s ⊢
        Entries name calls (Iris.Std.delete table c)
          { t with blocks := targetBlocks, calls := t.calls.filter (· != c) }
          { s with blocks := sourceBlocks, calls := s.calls.filter (· != c) } := by
      unfold Entries
      apply bigSepM_mono_of_forall
      intro k _
      exact entry_preserved (name := name) (calls := calls) (c := k)
        (preserveFilter t targetBlocks) (preserveFilter s sourceBlocks)
    unfold Entries at framed
    iapply framed $$ rest

/-- EndCall deletes exactly the call entry held by the public registry and
leaves a persistent token backed by the dead/issued interpretation. -/
theorem end_call {active : CallResource.Table}
    (target : SuffixStep t (exit c) (.inl afterExit) t')
    (source : SuffixStep s (exit c) (.inl afterExit) s')
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) (frame : IProp GF) :
    ⊢ CallResource.Authority calls active ∗ InterpAt name calls table t s ∗ Token name c ∗ frame ==∗
      CallResource.Authority calls (Iris.Std.delete active c) ∗ InterpAt name calls table t' s' ∗
      Token name c ∗ ⌜Dead t' s' c⌝ ∗ frame := by
  iintro ⟨auth, registry, #token, frame⟩
  ihave ⟨call, registry, %dead⟩ := take_closed target source issuedT issuedS $$ registry token
  iunfold CallResource.Authority at auth
  iunfold CallResource.Authority
  iunfold CallResource.Fragment at call
  imod (ghost_map_delete c (∅ : CallResource.Payload)) $$ auth call with auth
  imodintro
  iframe auth registry token %dead frame

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public
