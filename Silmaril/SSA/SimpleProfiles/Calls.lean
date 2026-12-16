module

public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.SSA.SQLite.CallsABI.Thms
import Silmaril.Proofs.SSA.SimpleProfiles.Calls

/-! # Finite helper calls, ordered effects and inlining -/

public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI hiding pthreadMutexEnter

variable {α β W E L B : Type} {env inner : Env}

/-- Sequencing at the tree level preserves the complete ordered handler traces. -/
theorem runCalls_bind (m : Model W E) (p : Tree (wrappers env) α)
    (k : α → Tree (wrappers env) β) :
    (p.bind k).runCalls m = (p.runCalls m).bind (fun r => (k r).runCalls m) :=
  Proofs.SSA.SimpleProfiles.runCalls_bind m p k

/-- Expand a whole wrapper into a different allowlist of leaf calls. Each helper
implementation must match its entire contract, including its domain. -/
theorem runCalls_expand (m n : Model W E) (p : Tree (wrappers env) α)
    (impl : (s : Site env) → s.decl.sig.Args → Tree (wrappers inner) s.decl.sig.Ret)
    (checked : ∀ s a, (impl s a).runCalls n = s.call m a) :
    (p.expand impl).runCalls n = p.runCalls m :=
  Proofs.SSA.SimpleProfiles.runCalls_expand m n p impl checked

/-- A wrapper inherits the union of the possible writes of all its admitted callees. -/
theorem runCalls_frames (m : Model W E) (p : Tree (wrappers env) α)
    (view : W → L → B) (writes : Site env → L → Prop)
    (siteFrame : ∀ (s : Site env) a, (s.call m a).frames view (writes s)) :
    (p.runCalls m).frames view (fun l => ∃ s, writes s l) :=
  Proofs.SSA.SimpleProfiles.runCalls_frames m p view writes siteFrame

/-- No wrapper event originates outside the admitted handlers. -/
theorem runCalls_events (m : Model W E) (p : Tree (wrappers env) α)
    (permits : Site env → E → Prop)
    (handlers : ∀ (s : Site env) a w tr r w', s.call m a w tr r w' →
      ∀ e ∈ tr, permits s e) :
    ∀ w tr v w', p.runCalls m w tr v w' → ∀ e ∈ tr, ∃ s, permits s e :=
  Proofs.SSA.SimpleProfiles.runCalls_events m p permits handlers

theorem runCalls_returns (m : Model W E) (p : Tree (wrappers env) α) (w : W)
    (available : ∀ (s : Site env) a w₀, (s.call m a).returns w₀) :
    (p.runCalls m).returns w :=
  Proofs.SSA.SimpleProfiles.runCalls_returns m p w available

/-- Rewrite one validated call into a deterministic implementation. Trace
prefix and post-state reach the continuation even if it ignores the reply. -/
theorem runCalls_inline (s : Site env) (m : Model W E) (a : s.decl.sig.Args)
    (f : Summary s.decl.sig W E) (k : s.decl.sig.Ret → Tree (wrappers env) α)
    (exactSummary : m s.decl = Contract.ofSummary f) :
    ((invoke s a).bind k).runCalls m = inlineSummary f a (fun r => (k r).runCalls m) :=
  inline_call s m a f (fun r => (k r).runCalls m) exactSummary

/-- This tree denotes exactly the native CallsABI wrapper. -/
theorem enter_calls (m : Model W E) (p : BitVec 64) :
    (pthreadMutexEnter p).runCalls m = SQLite.CallsABI.pthreadMutexEnter m p := rfl

theorem enter_effects (m : Model W E) (p : BitVec 64) (w : W) (tr : List E) (w' : W) :
    (pthreadMutexEnter p).runCalls m w tr () w' ↔ ∃ rc, lockSite.call m (p, ()) w tr rc w' :=
  enter_iff m p w tr w'

end Silmaril.SSA.SimpleProfiles
