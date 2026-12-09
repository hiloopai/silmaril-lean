module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Bind

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program Function callExpr)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {world localResources post : Assertion GF Phase}
variable {ext : ResultRel GF} {site : Site} {slot : Nat}

local bi (IProp GF)

private theorem selected {pool : Example18.Pool} {i : Nat} {e out : Source.Expr}
    (atCode : pool.threads[i]? = some (.inl e)) :
    (pool.replace i (asThread out) pool.state).threads[i]? = some (asThread out) :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.mp atCode).1

private theorem forced {step : Step} {pool next : Example18.Pool} {i : Nat} {e out : Source.Expr}
    (atCode : pool.threads[i]? = some (.inl e))
    (invert : ∀ {th σ}, step pool.state e th σ → th = asThread out ∧ σ = pool.state)
    (actual : Concurrent.PoolStep step pool i next) :
    next = pool.replace i (asThread out) pool.state := by
  cases actual with
  | run atActual edge =>
    cases Sum.inl.inj (Option.some.inj (atActual.symm.trans atCode))
    obtain ⟨rfl, rfl⟩ := invert edge
    rfl

private theorem paired {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {et es outT outS : Source.Expr} {rec : Assertion GF Phase}
    (frame : CodeFrame world localResources)
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (atT : p.target.threads[p.slot]? = some (.inl et))
    (atS : ready.threads[p.slot]? = some (.inl es))
    (edgeT : Activation.Step target p.target.state et (asThread outT) p.target.state)
    (edgeS : Activation.Step source ready.state es (asThread outS) ready.state)
    (invert : ∀ {th σ}, Activation.Step target p.target.state et th σ →
      th = asThread outT ∧ σ = p.target.state) :
    let current := p.after phase p.target ready;
    ⊢ Input (Activation.Step source) world localResources current ∗
      ▷ rec (replaceCode current outT outS) ==∗
      Advance (Activation.Step target) (Activation.Step source) world localResources rec p := by
  intro current
  iintro ⟨input, continuation⟩
  iunfold Input at input
  icases input with ⟨%valid, world, owned⟩
  unfold Advance
  iunfold Select
  imodintro
  isplitr [world owned continuation]
  · ipureintro
    exact ⟨_, .run atT edgeT⟩
  · iintro %next %actual
    have exactTarget := forced atT invert actual
    subst next
    have sourcePhysical := Concurrent.PoolStep.run atS edgeS
    have safe : Concurrent.PoolSafe (Activation.Step source)
        (ready.replace p.slot (asThread outS) ready.state) :=
      replay_safe (replay_single sourcePhysical) valid.1
    ihave ⟨afterWorld, afterOwned⟩ := frame current outT outS $$ [$world $owned]
    imodintro
    iunfold Matched
    iexists phase, ready, _
    isplitr [afterWorld afterOwned continuation]
    · ipureintro
      exact ⟨replay, sourcePhysical⟩
    · dsimp only [current, replaceCode, Position.after] at *
      inext
      isplitr [continuation]
      · iunfold Input
        iframe afterWorld afterOwned
        ipureintro
        exact ⟨safe, by simp [selected (out := outT) atT], by simp [selected (out := outS) atS]⟩
      · iexact continuation

theorem bind_let {p : Position Phase} {rt rs : Source.Result}
    (found : site.atRhs p.slot p.target p.source rt.toExpr rs.toExpr)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ ▷ sim (site.bound p rt rs) -∗ sim p := by
  intro sim
  obtain ⟨atT, atS⟩ := found
  iintro laterSim
  iapply intro_step
  iintro input
  have edgeT := (Callee.result_let_step_iff (program := target)
    (r := rt) (binder := site.binder) (rest := site.targetTail) (s := p.target.state)).mpr ⟨rfl, rfl⟩
  have edgeS := (Callee.result_let_step_iff (program := source)
    (r := rs) (binder := site.binder) (rest := site.sourceTail) (s := p.source.state)).mpr ⟨rfl, rfl⟩
  have matching := paired (p := p) (phase := p.phase) frame replay_refl atT atS edgeT edgeS
    (fun step => Callee.result_let_step_iff.mp step) (rec := sim)
  dsimp only [Position.after] at matching
  dsimp only [Site.bound] at *
  iapply matching $$ [$input $laterSim]

theorem resume_let (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (∀ p : Position Phase, ∀ rt : Source.Result, ∀ rs : Source.Result,
      ⌜p.slot = slot ∧ site.atRhs slot p.target p.source rt.toExpr rs.toExpr⌝ -∗
      ext slot rt rs -∗ ▷ sim (site.bound p rt rs)) -∗ Resume ext site slot sim := by
  intro sim
  iintro next
  iunfold Resume
  iintro %p %rt %rs %found results
  obtain ⟨rfl, atT, atS⟩ := found
  have present : p.slot = p.slot ∧ site.atRhs p.slot p.target p.source rt.toExpr rs.toExpr :=
    ⟨rfl, atT, atS⟩
  ihave laterSim := next $$ %p %rt %rs %present results
  iapply bind_let (target := target) (source := source) (post := post) present.2 frame $$ laterSim

theorem bind_body_let {p : Position Phase} {rt rs : Source.Result} {et es : Source.Expr}
    {binder : Option String}
    (found : site.atRhs p.slot p.target p.source (.letE binder rt.toExpr et) (.letE binder rs.toExpr es))
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ ▷ sim (site.bodyAt p (et.bindResult binder rt) (es.bindResult binder rs)) -∗ sim p := by
  intro sim
  obtain ⟨atT, atS⟩ := found
  have targetShape {s s' out} (step : Activation.Step target s (.letE binder rt.toExpr et) out s') :
      out = asThread (et.bindResult binder rt) := (Callee.result_let_step_iff.mp step).1
  have sourceShape {s s' out} (step : Activation.Step source s (.letE binder rs.toExpr es) out s') :
      out = asThread (es.bindResult binder rs) := (Callee.result_let_step_iff.mp step).1
  have targetRule {out state} :
      Activation.Step target p.target.state
        (.letE site.binder (.letE binder rt.toExpr et) site.targetTail) out state ↔
      out = asThread (.letE site.binder (et.bindResult binder rt) site.targetTail) ∧
        Activation.Step target p.target.state (.letE binder rt.toExpr et)
          (asThread (et.bindResult binder rt)) state := Callee.running_let_step_iff rfl targetShape
  have edgeT := targetRule.mpr ⟨rfl, Callee.result_let_step_iff.mpr ⟨rfl, rfl⟩⟩
  have edgeS := (Callee.running_let_step_iff (s := p.source.state)
    (binder := site.binder) (rest := site.sourceTail) rfl sourceShape).mpr
      ⟨rfl, Callee.result_let_step_iff.mpr ⟨rfl, rfl⟩⟩
  have matching := paired (p := p) (phase := p.phase) frame replay_refl atT atS edgeT edgeS
    (fun step => ⟨(targetRule.mp step).1, (Callee.result_let_step_iff.mp (targetRule.mp step).2).2⟩) (rec := sim)
  dsimp only [Position.after] at matching
  iintro continuation
  iapply intro_step
  iintro input
  dsimp only [Site.bodyAt] at *
  iapply matching $$ [$input $continuation]

theorem return_body {p : Position Phase} {rt rs : Source.Result}
    (slotEq : p.slot = slot) (results : site.atRhs slot p.target p.source rt.toExpr rs.toExpr) :
    ⊢ ext slot rt rs -∗
      Sim (Activation.Step target) (Activation.Step source) world localResources
        (BodyResult ext site slot localResources) p := by
  iintro related
  iapply intro_post
  iintro input
  iunfold Input at input
  icases input with ⟨_, world, owned⟩
  imodintro
  iframe world
  iunfold BodyResult
  iexists rt, rs
  iframe related owned
  ipureintro
  exact ⟨slotEq, results⟩

theorem expose_call_where {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {vt vs : Source.Result} {sim : Assertion GF Phase}
    {admit : Position Phase → Source.Result → Source.Result → Prop}
    (atCall : site.callAt (p.after phase p.target ready) vt vs)
    (admitted : admit (p.after phase p.target ready) vt vs)
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input (Activation.Step source) world localResources p ∗
      ext p.slot vt vs ∗ Resume ext site p.slot sim ==∗
      Request (Activation.Step source) world localResources ext site sim p admit := by
  iintro ⟨input, arguments, continuation⟩
  imod replay_input replay restore $$ input with current
  imodintro
  iunfold Request
  iexists phase, ready, vt, vs
  iframe current arguments continuation
  ipureintro
  exact ⟨replay, atCall, admitted⟩

theorem expose_call {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {vt vs : Source.Result} {sim : Assertion GF Phase}
    (atCall : site.atRhs p.slot p.target ready (callExpr site.name vt) (callExpr site.name vs))
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input (Activation.Step source) world localResources p ∗
      ext p.slot vt vs ∗ Resume ext site p.slot sim ==∗
      Request (Activation.Step source) world localResources ext site sim p :=
  expose_call_where (p := p) (phase := phase) (ready := ready) atCall True.intro replay restore

private theorem close_dispatch {p : Position Phase}
    {admit : Position Phase → Source.Result → Source.Result → Prop}
    (frame : CodeFrame world localResources)
    (table : let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
      ∀ fnS : Function, source site.name = some fnS →
        ∃ fnT : Function, target site.name = some fnT ∧
          ∀ q vt vs, q.slot = p.slot → site.callAt q vt vs → admit q vt vs →
            (ext p.slot vt vs ∗ Resume ext site p.slot sim) ⊢
              sim (site.bodyAt q (fnT.apply vt) (fnS.apply vs))) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p admit) -∗ sim p := by
  intro sim
  iintro request
  iapply intro_step
  iintro input
  imod request $$ input with exposed
  iunfold Request at exposed
  icases exposed with ⟨%phase, %ready, %vt, %vs, %physical, current, arguments, resume⟩
  iunfold Input at current
  icases current with ⟨%valid, world, owned⟩
  obtain ⟨replay, atCall, admitted⟩ := physical
  obtain ⟨atT, atS⟩ := atCall
  obtain ⟨_, _, actualSource⟩ := valid.1 .refl atS
  obtain ⟨fnS, foundS, _, _⟩ := Callee.call_let_step_iff.mp actualSource
  obtain ⟨fnT, foundT, contract⟩ := table fnS foundS
  let outT : Source.Expr := .letE site.binder (fnT.apply vt) site.targetTail
  let outS : Source.Expr := .letE site.binder (fnS.apply vs) site.sourceTail
  have edgeT : Activation.Step target p.target.state
      (.letE site.binder (callExpr site.name vt) site.targetTail) (asThread outT) p.target.state :=
    Callee.call_let_step_iff.mpr ⟨fnT, foundT, rfl, rfl⟩
  have edgeS : Activation.Step source ready.state
      (.letE site.binder (callExpr site.name vs) site.sourceTail) (asThread outS) ready.state :=
    Callee.call_let_step_iff.mpr ⟨fnS, foundS, rfl, rfl⟩
  have invert {th σ} (step : Activation.Step target p.target.state
      (.letE site.binder (callExpr site.name vt) site.targetTail) th σ) :
      th = asThread outT ∧ σ = p.target.state := by
    obtain ⟨fn, lookup, rfl, rfl⟩ := Callee.call_let_step_iff.mp step
    cases Option.some.inj (lookup.symm.trans foundT)
    exact ⟨rfl, rfl⟩
  ihave follow := contract (p.after phase p.target ready) vt vs rfl ⟨atT, atS⟩ admitted $$ [$arguments $resume]
  ihave restored : Input (Activation.Step source) world localResources (p.after phase p.target ready) $$ [world owned]
  · iunfold Input
    iframe world owned %valid
  · dsimp only [Site.bodyAt, outT, outS] at *
    iapply paired (phase := phase) frame replay atT atS edgeT edgeS invert $$ [$restored follow]
    inext
    iexact follow

theorem close_returning {p : Position Phase}
    (table : Returning target source ext site p.slot)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p) -∗ sim p := by
  intro sim
  apply close_dispatch frame
  intro outer fnS foundS
  obtain ⟨fnT, foundT, run⟩ := table fnS foundS
  refine ⟨fnT, foundT, ?_⟩
  intro q vt vs slotEq atCall _
  iintro ⟨arguments, resume⟩
  ihave ⟨%rt, %rs, %applied, results⟩ := run vt vs $$ arguments
  obtain ⟨bodyT, bodyS⟩ := applied
  let after := site.bodyAt q (fnT.apply vt) (fnS.apply vs)
  have returned : after.slot = p.slot ∧ site.atRhs p.slot after.target after.source rt.toExpr rs.toExpr := by
    obtain ⟨atT, atS⟩ := atCall
    refine ⟨slotEq, ?_⟩
    rw [← slotEq]
    dsimp only [after, Site.bodyAt, replaceCode, Position.after]
    rw [bodyT, bodyS]
    exact ⟨selected atT, selected atS⟩
  iunfold Resume at resume
  iapply resume $$ %after %rt %rs %returned results

theorem close_installed {p : Position Phase}
    {admit : Position Phase → Source.Result → Source.Result → Prop}
    (table : Installed target source world localResources ext site p.slot admit)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p admit) -∗ sim p := by
  intro sim
  apply close_dispatch frame
  intro outer fnS foundS
  obtain ⟨fnT, foundT, run⟩ := table fnS foundS
  refine ⟨fnT, foundT, ?_⟩
  intro q vt vs slotEq atCall admitted
  iintro ⟨args, continuation⟩
  ihave body := run q vt vs slotEq atCall admitted $$ args
  iapply bind_post $$ %(site.bodyAt q (fnT.apply vt) (fnS.apply vs)) body [continuation]
  iintro %endAt result
  iunfold BodyResult at result
  icases result with ⟨%rt, %rs, %hasResults, related, resources⟩
  iframe resources
  iunfold Resume at continuation
  iapply continuation $$ %endAt %rt %rs %hasResults related

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
