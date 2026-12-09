module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program Function callExpr ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open TagView.Mixed (PrivateSeparated)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors}

local bi (IProp GF)

@[expose] def g : Site := identitySite "g"

private theorem identity_returning {target source : Program} {site : Site} {i : Nat}
    (ext : ResultRel GF) {xt xs : String}
    (lookT : target site.name = some ⟨xt, .var xt⟩)
    (lookS : source site.name = some ⟨xs, .var xs⟩) :
    Returning target source ext site i := by
  intro fnS found
  cases Option.some.inj (lookS.symm.trans found)
  refine ⟨⟨xt, .var xt⟩, lookT, ?_⟩
  intro vt vs
  iintro arguments
  iexists vt, vs
  iframe arguments
  ipureintro
  simp [Function.apply, Expr.subst]

variable [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

private theorem write_frame (names : Names) (scalar : ScalarRel) (calls : CallResource.Table)
    (call : CallId) (payload : CallResource.Payload) (loc : Location) (tag : Sparse.NumericTag) :
    CodeFrame (writeWorld (GF := GF) names scalar calls) (writerResources names call payload loc tag) :=
  fun _ _ _ => .rfl

/-- A named caller let observes both returns and still owns the protecting call. -/
@[expose] def liveReturn (ext : ResultRel GF) (localResources : Assertion GF WritePhase)
    (call : CallId) (tag : Sparse.NumericTag) (loc : Location) : Assertion GF WritePhase :=
  fun p => iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
    ⌜p.target.threads[p.slot]? = some (.inr rt) ∧ p.source.threads[p.slot]? = some (.inr rs) ∧
      CallResource.ProtectedAt p.target.state call tag loc ∧
      CallResource.ProtectedAt p.source.state call tag loc⌝ ∗
    ext p.slot rt rs ∗ localResources p)

private theorem live_at_return {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} {p : Position WritePhase} {rt rs : Source.Result}
    (atT : p.target.threads[p.slot]? = some (.inr rt)) (atS : p.source.threads[p.slot]? = some (.inr rs))
    (ensures : CallResource.Ensures payload tag loc) :
    let world := writeWorld (GF := GF) names scalar calls;
    let localResources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    ⊢ ext p.slot rt rs -∗ Sim (Activation.Step target) (Activation.Step source)
      world localResources (liveReturn ext localResources call tag loc) p := by
  intro world localResources ext
  iintro relation
  iapply intro_post
  iintro input
  iunfold Input at input
  icases input with ⟨_, state, resources⟩
  dsimp only [world, localResources] at *
  iunfold writeWorld at state
  iunfold World at state
  icases state with ⟨related, authority, views⟩
  iunfold writerResources at resources
  icases resources with ⟨call, writer⟩
  ihave ⟨%access, authority, call⟩ := CallResource.ensuring_access ensures $$ [$authority $call]
  imodintro
  isplitl [related authority views]
  · iunfold writeWorld
    iunfold World
    iframe related authority views
  · iunfold liveReturn
    iexists rt, rs
    iunfold writerResources
    iframe call writer relation
    ipureintro
    exact ⟨atT, atS, access.2.1, access.2.2⟩

private theorem identity_resume {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} (name : String) (slot : Nat)
    (ensures : CallResource.Ensures payload tag loc) :
    let world := writeWorld (GF := GF) names scalar calls;
    let localResources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let post := liveReturn ext localResources call tag loc;
    ⊢ Resume ext (identitySite name) slot
      (Sim (Activation.Step target) (Activation.Step source) world localResources post) := by
  intro world localResources ext post
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  iapply (resume_let (site := identitySite name) (slot := slot) (post := post) frame)
  iintro %q %rt %rs %atReturn relation
  obtain ⟨sameSlot, atT, atS⟩ := atReturn
  inext
  let p := (identitySite name).bound q rt rs
  have result (r : Source.Result) : asThread r.toExpr = .inr r := by cases r <;> rfl
  have bind (r : Source.Result) :
      (Expr.var "returned" : Source.Expr).bindResult (some "returned") r = r.toExpr := by
    simp [Expr.bindResult, Expr.subst]
  have results : p.target.threads[p.slot]? = some (.inr rt) ∧ p.source.threads[p.slot]? = some (.inr rs) := by
    dsimp only [p, Site.bound, replaceCode, Position.after, Concurrent.Pool.replace, identitySite]
    rw [bind, bind, result, result, sameSlot]
    exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1⟩
  dsimp only [world, localResources, post, ext] at *
  iapply (live_at_return (names := names) (scalar := scalar) (calls := calls) (call := call)
    (target := target) (source := source) results.1 results.2 ensures) $$ [relation]
  dsimp only [p, Site.bound, replaceCode, Position.after]
  rw [sameSlot]
  iexact relation

/-- Physically dispatch identity bodies with different binder names and
return the public result through the caller's named let. Retain the live
call fragment and private writer bundle in the postcondition. -/
theorem protected_g_identity {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {p : Position WritePhase}
    (ensures : CallResource.Ensures payload tag loc)
    (lookT : target "g" = some ⟨xt, .var xt⟩)
    (lookS : source "g" = some ⟨xs, .var xs⟩)
    (atCall : g.atRhs p.slot p.target p.source
      (callExpr "g" (.val [.pointer publicLoc publicTag]))
      (callExpr "g" (.val [.pointer publicLoc publicTag]))) :
    let world := writeWorld (GF := GF) names scalar calls;
    let localResources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let post := liveReturn ext localResources call tag loc;
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗
      Sim (Activation.Step target) (Activation.Step source) world localResources post p := by
  intro world localResources ext post
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post
  have table := identity_returning (i := p.slot) (site := g) ext lookT lookS
  iintro publicTag
  iapply (close_returning (p := p) (post := post) table frame)
  iintro input
  iapply expose_call (p := p) (phase := p.phase) (sim := sim) (ext := ext)
    atCall replay_refl bupd_intro $$ [$input publicTag]
  isplitl [publicTag]
  · dsimp only [ext, publicResult, publicValues, publicScalar, PublicScalar.withCalls]
    iframe publicTag
    exact pure_intro (by trivial)
  · dsimp only [sim, world, localResources, ext, post, g]
    iapply identity_resume (names := names) (scalar := scalar) (calls := calls)
      (call := call) (target := target) (source := source) "g" p.slot ensures

private theorem apply_storeThenReturn (x : String) (loc : Location) (tag : Sparse.NumericTag)
    (value : Int) (r : Source.Result) :
    (storeThenReturn x loc tag value).apply r =
      seq (Callee.store ⟨loc, tag, 1⟩ (.integer value)) r.toExpr := by
  simp [storeThenReturn, Function.apply, Callee.store, seq, Expr.subst]

/-- The unfilled body proof is uniform in the actual arguments and pools.
It spends one physical protected write pair and one inner binding pair. -/
theorem protected_store_body {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} {xt xs : String} {valueT valueS : Int} (name : String) (slot : Nat)
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (lookT : target name = some (storeThenReturn xt loc tag valueT))
    (lookS : source name = some (storeThenReturn xs loc tag valueS)) :
    let reserved : WritePhase := ⟨kinds, mt, ms, .reserved, oldT, oldS⟩;
    InstalledBody target source (writeWorld (GF := GF) names scalar calls)
      (writerResources names call payload loc tag) (publicResult names.tags) name slot
      (fun q _ _ => q.phase = reserved) := by
  intro reserved fnS found
  cases Option.some.inj (lookS.symm.trans found)
  refine ⟨storeThenReturn xt loc tag valueT, lookT, ?_⟩
  intro p vt vs slotEq presentT presentS admitted
  obtain ⟨phase, i, t, s⟩ := p
  change phase = reserved at admitted
  change i = slot at slotEq
  subst phase i
  rw [apply_storeThenReturn, apply_storeThenReturn]
  let et := seq (Callee.store ⟨loc, tag, 1⟩ (.integer valueT)) vt.toExpr
  let es := seq (Callee.store ⟨loc, tag, 1⟩ (.integer valueS)) vs.toExpr
  let atBody := replaceCode (Position.mk reserved slot t s) et es
  obtain ⟨_, presentT⟩ := Option.isSome_iff_exists.mp presentT
  obtain ⟨_, presentS⟩ := Option.isSome_iff_exists.mp presentS
  have atT : atBody.target.threads[slot]? = some (.inl et) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp presentT).1
  have atS : atBody.source.threads[slot]? = some (.inl es) :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp presentS).1
  let localResources := writerResources (GF := GF) names call payload loc tag
  let world := writeWorld (GF := GF) names scalar calls
  let post := BodyReturns (publicResult (GF := GF) names.tags) slot localResources
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  iintro args
  dsimp only [atBody, replaceCode, Position.after] at *
  iapply (protected_write (names := names) (scalar := scalar) (calls := calls)
    (targetProgram := target) (sourceProgram := source) atT atS ensures separateT separateS post) $$ [args]
  iintro %next %back %afterWrite
  inext
  let q : Position WritePhase := ⟨reserved.activate tag loc valueT valueS, slot, next, back⟩
  let inner : Site := ⟨"", none, vt.toExpr, vs.toExpr⟩
  let poison : Source.Result := .val [.poison]
  have found : inner.atRhs q.slot q.target q.source poison.toExpr poison.toExpr :=
    ⟨afterWrite.1.selected, afterWrite.2.1.selected⟩
  iapply (bind_let (target := target) (source := source) (post := post) found frame) $$ [args]
  inext
  let returned := inner.bound q poison poison
  have asResult (r : Source.Result) : asThread r.toExpr = .inr r := by cases r <;> rfl
  have atResultT : returned.target.threads[slot]? = some (.inr vt) := by
    dsimp only [returned, Site.bound, inner, q, replaceCode, Position.after, Concurrent.Pool.replace,
      Expr.bindResult, Option.elim]
    rw [asResult]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp afterWrite.1.selected).1
  have atResultS : returned.source.threads[slot]? = some (.inr vs) := by
    dsimp only [returned, Site.bound, inner, q, replaceCode, Position.after, Concurrent.Pool.replace,
      Expr.bindResult, Option.elim]
    rw [asResult]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp afterWrite.2.1.selected).1
  dsimp only [post]
  iapply (return_unfilled (p := returned) (target := target) (source := source) (world := world)
    (localResources := localResources) (ext := publicResult names.tags) (slot := slot) rfl
    atResultT atResultS) $$ args

private theorem close_protected_f {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase} {site : Site}
    (callee : site.name = "f")
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : site.callAt p (.val [.pointer publicLoc publicTag]) (.val [.pointer publicLoc publicTag])) :
    let world := writeWorld (GF := GF) names scalar calls;
    let resources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let sim := Sim (Activation.Step target) (Activation.Step source) world resources (liveReturn ext resources call tag loc);
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗ Resume ext site p.slot sim -∗ sim p := by
  intro world resources ext sim
  let frame : CodeFrame world resources := write_frame names scalar calls call payload loc tag
  have resource : ResourceFrame [⟨site.binder, site.targetTail⟩] [⟨site.binder, site.sourceTail⟩]
      world resources := ⟨fun _ => .rfl, fun _ => .rfl⟩
  have table := protected_store_body (GF := GF) (names := names) (scalar := scalar) (calls := calls)
    (call := call) site.name p.slot (oldT := oldT) (oldS := oldS)
    ensures separateT separateS (callee.symm ▸ lookT) (callee.symm ▸ lookS)
  iintro publicTag continuation
  dsimp only [sim] at *
  iapply (close_unfilled table resource frame)
  iintro input
  iapply expose_call_where (p := p) (phase := p.phase) (ready := p.source) (ext := ext)
    atCall phase replay_refl bupd_intro $$ [$input $continuation publicTag]
  dsimp only [ext, publicResult, publicValues, publicScalar, PublicScalar.withCalls]
  iframe publicTag
  exact pure_intro (by trivial)

@[expose] def discardSite : Site := ⟨"f", none, .val [.integer 17], .val [.integer 17]⟩

private theorem discard_resume {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} (slot : Nat) (ensures : CallResource.Ensures payload tag loc) :
    let world := writeWorld (GF := GF) names scalar calls;
    let resources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let post := liveReturn ext resources call tag loc;
    ⊢ Resume ext discardSite slot (Sim (Activation.Step target) (Activation.Step source) world resources post) := by
  intro world resources ext post
  let frame : CodeFrame world resources := write_frame names scalar calls call payload loc tag
  iapply (resume_let (site := discardSite) (slot := slot) (post := post) frame)
  iintro %q %rt %rs %atReturn _
  obtain ⟨same, foundT, foundS⟩ := atReturn
  inext
  let after := discardSite.bound q rt rs
  let result : Source.Result := .val [.integer 17]
  have atT : after.target.threads[after.slot]? = some (.inr result) := by
    have inside : q.slot < q.target.threads.length :=
      same.symm ▸ (List.getElem?_eq_some_iff.mp foundT).1
    exact List.getElem?_set_self inside
  have atS : after.source.threads[after.slot]? = some (.inr result) := by
    have inside : q.slot < q.source.threads.length :=
      same.symm ▸ (List.getElem?_eq_some_iff.mp foundS).1
    exact List.getElem?_set_self inside
  dsimp only [world, resources, post, ext] at *
  iapply (live_at_return (names := names) (scalar := scalar) (calls := calls) (call := call)
    (target := target) (source := source) atT atS ensures)
  dsimp only [result, publicResult, publicValues, publicScalar, PublicScalar.withCalls]
  isplitr []
  · exact pure_intro rfl
  · exact true_intro


/-- The named caller returns the pointer supplied by the installed protected body. -/
theorem protected_f_store_return {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : (identitySite "f").callAt p (.val [.pointer publicLoc publicTag]) (.val [.pointer publicLoc publicTag])) :
    let world := writeWorld (GF := GF) names scalar calls;
    let resources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let sim := Sim (Activation.Step target) (Activation.Step source) world resources (liveReturn ext resources call tag loc);
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗ sim p := by
  intro world resources ext sim
  iintro publicTag
  dsimp only [world, resources, ext, sim]
  iapply (close_protected_f (names := names) (scalar := scalar) (calls := calls) (call := call)
    rfl ensures separateT separateS phase lookT lookS atCall) $$ [$publicTag]
  iapply (identity_resume (names := names) (scalar := scalar) (calls := calls)
    (call := call) (target := target) (source := source) "f" p.slot ensures)

/-- The anonymous caller discards that body result and returns its own integer. -/
theorem protected_f_store_discard {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : discardSite.callAt p (.val [.pointer publicLoc publicTag]) (.val [.pointer publicLoc publicTag])) :
    let world := writeWorld (GF := GF) names scalar calls;
    let resources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let sim := Sim (Activation.Step target) (Activation.Step source) world resources (liveReturn ext resources call tag loc);
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗ sim p := by
  intro world resources ext sim
  iintro publicTag
  dsimp only [world, resources, ext, sim]
  iapply (close_protected_f (names := names) (scalar := scalar) (calls := calls) (call := call)
    rfl ensures separateT separateS phase lookT lookS atCall) $$ [$publicTag]
  iapply (discard_resume (names := names) (scalar := scalar) (calls := calls)
    (call := call) (target := target) (source := source) p.slot ensures)

section FiniteObservation

open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

omit [CallResource.Resource GF] [HeapView.Resource GF] in
private theorem observe_scalar (tags : GName) (left right : Sparse.Scalar) :
    publicScalar (GF := GF) tags left right ⊢ ⌜left = right ∨ right = .poison⌝ := by
  cases left <;> cases right <;> dsimp only [publicScalar, PublicScalar.withCalls]
  all_goals first
    | exact pure_intro (.inr rfl)
    | exact false_elim
    | iintro %same; cases same; exact pure_intro (.inl rfl)
    | iintro ⟨%same, _⟩; obtain ⟨rfl, rfl⟩ := same; exact pure_intro (.inl rfl)

omit [CallResource.Resource GF] [HeapView.Resource GF] in
theorem observe_public (tags : GName) (i : Nat) (left right : Source.Result) :
    publicResult (GF := GF) tags i left right ⊢ ⌜publicObservation left right⌝ := by
  cases left with
  | val xs =>
    cases right with
    | place => exact false_elim
    | val ys =>
      dsimp only [publicResult, publicObservation]
      induction xs generalizing ys with
      | nil =>
        cases ys with
        | nil => exact pure_intro trivial
        | cons => exact false_elim
      | cons a xs ih =>
        cases ys with
        | nil => exact false_elim
        | cons b ys =>
          iunfold publicValues
          iintro ⟨head, tail⟩
          ihave %seen := observe_scalar tags a b $$ head
          ihave %rest := ih ys $$ tail
          ipureintro
          exact ⟨seen, rest⟩
  | place p =>
    cases right with
    | val => exact false_elim
    | place q =>
      obtain ⟨loc, tag, bytes⟩ := p
      obtain ⟨loc', tag', bytes'⟩ := q
      dsimp only [publicResult, publicObservation, publicScalar, PublicScalar.withCalls]
      iintro ⟨%size, %same, _⟩
      obtain ⟨rfl, rfl⟩ := same
      subst bytes'
      exact pure_intro rfl

private def observedProtector (call : CallId) (tag : Sparse.NumericTag) (loc : Location) : Observation :=
  fun slot t s => Returns publicObservation slot t s ∧
    CallResource.ProtectedAt t.state call tag loc ∧ CallResource.ProtectedAt s.state call tag loc

/-- Finite observation of the installed effectful call from an initialized
Iris input. Keep the physical return slots and the live protector on both heaps. -/
theorem protected_f_finite_return {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase} {n : Nat} {last : Example18.Pool} {result : Source.Result}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : (identitySite "f").callAt p (.val [.pointer publicLoc publicTag]) (.val [.pointer publicLoc publicTag]))
    (run : Concurrent.PoolSteps (Activation.Step target) p.target (List.replicate n p.slot) last)
    (returned : last.threads[p.slot]? = some (.inr result))
    (initial : ⊢ |==> ∃ names : Names,
      Input (Activation.Step source) (writeWorld (GF := GF) names scalar calls)
        (writerResources names call payload loc tag) p ∗ TagView.Fragment names.tags publicTag .publicTag) :
    ∃ sourceEnd vs, Replay (Activation.Step source) p.slot p.source sourceEnd ∧
      sourceEnd.threads[p.slot]? = some (.inr vs) ∧ publicObservation result vs ∧
      CallResource.ProtectedAt last.state call tag loc ∧ CallResource.ProtectedAt sourceEnd.state call tag loc := by
  let world := fun names => writeWorld (GF := GF) names scalar calls
  let owned := fun names => writerResources (GF := GF) names call payload loc tag
  let post := fun names : Names => liveReturn (publicResult (GF := GF) names.tags) (owned names) call tag loc
  let observe := observedProtector call tag loc
  have project (names : Names) (q : Position WritePhase) : post names q ⊢ ⌜observe q.slot q.target q.source⌝ := by
    dsimp only [post]
    iunfold liveReturn
    iintro ⟨%rt, %rs, %facts, related, _⟩
    ihave %seen := observe_public names.tags q.slot rt rs $$ related
    ipureintro
    exact ⟨⟨rt, rs, facts.1, facts.2.1, seen⟩, facts.2.2⟩
  have terminal : Terminal (Activation.Step target) observe :=
    fun observed => returns_terminal (Activation.Step target) publicObservation observed.1
  have ready : ⊢ |==> ∃ names : Names, Input (Activation.Step source) (world names) (owned names) p ∗
      Sim (Activation.Step target) (Activation.Step source) (world names) (owned names) (post names) p := by
    ihave initial := initial
    imod initial with ⟨%names, input, publicTag⟩
    ihave sim := protected_f_store_return (names := names) (scalar := scalar) (calls := calls)
      (call := call) ensures separateT separateS phase lookT lookS atCall $$ publicTag
    imodintro
    iexists names
    dsimp only [world, owned, post]
    iframe input sim
  obtain ⟨back, replay, progress | seen⟩ := finite_allocated (observe := observe) terminal project run ready
  · obtain ⟨_, selected⟩ := progress
    exact False.elim (returned_stuck returned selected)
  · obtain ⟨⟨rt, rs, atT, atS, agree⟩, access⟩ := seen
    cases Sum.inr.inj (Option.some.inj (returned.symm.trans atT))
    exact ⟨back, rs, replay, atS, agree, access⟩

end FiniteObservation

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
