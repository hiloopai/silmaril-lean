module

public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
public import Silmaril.Logic.Lem.Shallow.Batch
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

theorem run_link (size : Nat) (r : Rules) (D : Core.TypeModel)
    (hooks : Hooks (some r) D) (fs : List Surface.File) :
    run (link size r D hooks fs) = linkFilesWith r D hooks fs :=
  Proofs.run_link size r D hooks fs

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

def Cursor.commit (c : Cursor r) (a : arg c.steps) (h : request c.steps = .ok a) : Cursor r :=
  ⟨next c.steps a, c.same.trans (advance _ a h)⟩

/-- Finish directly at any cut. This still checks every remaining job. -/
def Cursor.finish (c : Cursor r) (h : (run c.steps).toOption.isSome) : {x // r = .ok x} :=
  let b := success _ h
  ⟨b.val, c.same.trans b.property⟩

end Checkpoint

variable {ss : Sources} {t : Surface.Target} (p : Parsed ss) (plan : Standard.Prepared t)
  (cache : {b // linkFilesWith plan.rules plan.types plan.hooks p.val = .ok b})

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
    Standard.linkSources t ss full reals profile = .ok (p.cached plan cache) := by
  have h : (linkFilesWith plan.rules plan.types plan.hooks p.val).toOption.isSome := by rw [cache.property]; rfl
  rw [p.cached_eq_start plan cache h]
  exact p.start_standard_ok e h

end Silmaril.Logic.Lem.Shallow
