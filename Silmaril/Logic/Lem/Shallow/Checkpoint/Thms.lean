module

public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
public import Silmaril.Logic.Lem.Shallow.Batch
public import Silmaril.Logic.Lem.Scheduling.Thms
import Silmaril.Proofs.Logic.Lem.Shallow.Checkpoint

/-! # Exact compiler batches and source-linked checkpoints -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration

namespace Checkpoint

/-- No success premise. Errors and typed results both agree. -/
theorem compile_append (fuel : Nat) (w : World) (h : Hooks w.rules w.types) (xs ys : List Job) :
    compileWith fuel w h (xs ++ ys) = (compileWith fuel w h xs).bind (resume h fuel ys) :=
  Proofs.compile_append fuel w h xs ys

theorem run_after (size : Nat) (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D)
    (fs : List Surface.File) {prev} (imports : DevelopmentWith r D prev) :
    run (after size r D hooks fs imports) = linkAfter hooks imports fs :=
  Proofs.run_after size r D hooks fs imports

theorem run_link (size : Nat) (r : Rules) (D : Core.TypeModel)
    (hooks : Hooks (some r) D) (fs : List Surface.File) :
    run (link size r D hooks fs) = linkFilesWith r D hooks fs :=
  run_after size r D hooks fs (empty r D)

variable {α : Type 1} {r : Check α}

theorem advance (s : Steps α) (a : arg s) (e : request s = .ok a) :
    run s = run (next s a) := by cases s <;> simp_all [run, next, request] <;> rfl

/-- The equation is with the entire ordinary computation. -/
structure Cursor (r : Check α) where
  steps : Steps α
  same : r = run steps

def start (size : Nat) {t} (p : Standard.Prepared t) (fs : List Surface.File) :
    Cursor (linkFilesWith p.rules p.types p.hooks fs) :=
  ⟨link size p.rules p.types p.hooks fs, (run_link ..).symm⟩

/-- Continue from the exact exported world and policy of a previous link. -/
def continueFrom (size : Nat) {t ss} (imports : Standard.Linked t ss) (fs : List Surface.File) :
    Cursor (linkAfter imports.prepared.hooks imports.development fs) :=
  ⟨after size _ _ imports.prepared.hooks fs imports.development, (run_after ..).symm⟩

def Cursor.commit (c : Cursor r) (a : arg c.steps) (h : request c.steps = .ok a) : Cursor r :=
  ⟨next c.steps a, c.same.trans (advance _ a h)⟩

/-- Finish directly at any cut. This still checks every remaining job. -/
def Cursor.finish (c : Cursor r) (h : (run c.steps).toOption.isSome) : {x // r = .ok x} :=
  let b := success _ h
  ⟨b.val, c.same.trans b.property⟩

/-- The two successful calls suffice. Neither input list has to be sorted.
All checks of the full link, including the final availability check, agree. -/
theorem append_ok {r D h xs ys} {a : DevelopmentWith r D xs} {b : DevelopmentWith r D (xs ++ ys)}
    (pre : linkFilesWith r D h xs = .ok a) (post : linkAfter h a ys = .ok b) :
    linkFilesWith r D h (xs ++ ys) = .ok b :=
  Proofs.append_ok pre post

/-- The whole typed result on a fixed carrier plan, as returned by `Cursor.finish`. -/
abbrev Cache {t} (p : Standard.Prepared t) (fs : List Surface.File) :=
  {b // linkFilesWith p.rules p.types p.hooks fs = .ok b}

variable {t : Surface.Target} {plan : Standard.Prepared t} {xs ys : List Surface.File}

/-- The same prefix may be extended any number of times on this plan. -/
def Cache.append (a : Cache plan xs) (b : {v // linkAfter plan.hooks a.val ys = .ok v}) :
    Cache plan (xs ++ ys) :=
  ⟨b.val, append_ok a.property b.property⟩

/-- The successful link itself witnesses the scheduler's choice. -/
theorem Cache.scheduled (a : Cache plan xs) : Scheduling.Schedule [] xs a.val.order :=
  Proofs.scheduled a.property

/-- Change the supplied order only with evidence of a common priority schedule. -/
def Cache.reindex (a : Cache plan xs) (other : Scheduling.Schedule [] ys a.val.order) : Cache plan ys :=
  let s := a.scheduled
  let move := Build.reindex (t := plan.rules.target) (reg := []) (w := World.start plan.rules plan.types)
    (other.perm.trans s.perm.symm)
  ⟨move a.val, (other.linkAfter_eq (imports := empty plan.rules plan.types) (adapter := plan.hooks) s).trans
    (congrArg (Except.map move) a.property)⟩

variable {ss more : Sources} {d : Standard.Linked t ss} {next : Standard.Linked t (ss ++ more)}

/-- A linked value already carries an exact parse. Recover or supply the
file equation for its own carrier table, even when later files need it. -/
theorem start_iff :
    d.prepared.start ss = .ok d ↔
    linkFilesWith d.prepared.rules d.prepared.types d.prepared.hooks d.source.inputs = .ok d.development :=
  Proofs.start_iff

/-- Recover the file cache from an existing source replay. In the reverse
direction both checks concern precisely the stored inputs. -/
theorem source_iff {full rr profile} :
    Standard.linkSources t ss full rr profile = .ok d ↔
    Standard.prepare t d.source.inputs full rr profile = .ok d.prepared ∧
    linkFilesWith d.prepared.rules d.prepared.types d.prepared.hooks d.source.inputs = .ok d.development :=
  Proofs.source_iff

/-- Compose existing Standard certificates without reducing either link.
The result serves as the prefix for another segment. -/
theorem extend_ok (pre : d.prepared.start ss = .ok d) (post : Standard.linkAfter d more = .ok next) :
    next.prepared.start (ss ++ more) = .ok next :=
  start_iff.mpr (Proofs.after_link (start_iff.mp pre) post)

end Checkpoint

variable {ss : Sources} {t : Surface.Target} (p : Parsed ss) (plan : Standard.Prepared t)
  (cache : Checkpoint.Cache plan p.val)

/-- Keep the cached development as the data used by all later projections. -/
def Parsed.cached : Standard.Linked t ss :=
  ⟨plan, p.val, p.property, cache.val⟩

/-- Existing developments can use the cache for any observation. -/
theorem Parsed.cached_eq_start (h : (linkFilesWith plan.rules plan.types plan.hooks p.val).toOption.isSome) :
    p.cached plan cache = p.start plan h :=
  congrArg (fun b => (⟨plan, p.val, p.property, b⟩ : Standard.Linked t ss))
    (Except.ok.inj (cache.property.symm.trans (success _ h).property))

/-- Preparation must be for exactly the certified input list and profile. -/
theorem Parsed.cached_ok {full reals profile}
    (e : Standard.prepare t p.val full reals profile = .ok plan) :
    Standard.linkSources t ss full reals profile = .ok (p.cached plan cache) :=
  Checkpoint.source_iff.mpr ⟨e, cache.property⟩

variable {prev : Sources} (imports : Standard.Linked t prev)
  (suffix : {b // linkAfter imports.prepared.hooks imports.development p.val = .ok b})

def Parsed.cachedAfter : Standard.Linked t (prev ++ ss) :=
  let files := Parsed.append ⟨imports.source.inputs, imports.source.parsed⟩ p
  ⟨imports.prepared, files.val, files.property, suffix.val⟩

theorem Parsed.cachedAfter_ok : Standard.linkAfter imports ss = .ok (p.cachedAfter imports suffix) := by
  unfold Standard.linkAfter; split
  · rename_i e eq; cases eq.symm.trans p.property
  · rename_i fs eq; cases Except.ok.inj (eq.symm.trans p.property); rw [suffix.property]; rfl

end Silmaril.Logic.Lem.Shallow
