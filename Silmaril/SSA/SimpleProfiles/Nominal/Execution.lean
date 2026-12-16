module

public import Silmaril.SSA.SimpleProfiles.Nominal.Erasure

/-! # Execute void-pointer SSA with the nominal obligations still in force -/

@[expose] public section
namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI (Model Rel)
open SQLite.CallsABI.Nominal (Extent Location Block)

variable {s : Schema} {α W E : Type}

/-- External evidence attached to an object pointer. Allocation identities
are distinct from addresses. Only the native address space is supported. -/
structure Origin where
  tag : String
  space : Nat
  loc : Location Nat
  block : Block
  capacity : Nat

/-- Authoritative liveness and provenance supplied by the front end.
Use only when each (tag, address) denotes a unique origin in this world. -/
structure Objects where
  live : Nat → Option Block
  origin : String → BitVec 64 → Option Origin

def Origin.valid (o : Origin) (os : Objects) (p : Ptr s) (extent : Extent) (addr : BitVec 64) :
    Prop :=
  o.tag = p.tag ∧ o.space = 0 ∧ addr ≠ 0#64 ∧ (extent.valid ∧ extent.size ≤ o.capacity) ∧
  o.loc.address o.block = addr.toNat ∧ o.loc.within os.live o.block extent

instance (o : Origin) (os : Objects) (p : Ptr s) (extent : Extent) (addr : BitVec 64) :
    Decidable (o.valid os p extent addr) := by
  unfold Origin.valid Location.within
  infer_instance

/-- Recover a usable object only with the exact tag, address, extent,
alignment and live allocation. Missing metadata rejects the operation. -/
def Objects.recover? (os : Objects) (p : Ptr s) (extent : Extent) (addr : BitVec 64) :
    Option { o : Origin // o.valid os p extent addr } := do
  let o ← os.origin p.tag addr
  if ok : o.valid os p extent addr then return ⟨o, ok⟩ else none

def Cell.live (c : Cell s) (os : Objects) (addr : BitVec 64) : Bool :=
  (os.recover? c.ptr c.extent addr).isSome &&
    decide (c.extent.contains ⟨byteCount c.value.val.erase, byteCount c.value.val.erase⟩ c.off)

/-- A zero-offset embedded view must retain the parent's allocation
identity and offset. Require consistent evidence for both pointer tags. -/
def First.live (f : First s) (os : Objects) (addr : BitVec 64) : Bool :=
  match os.recover? f.parent f.outer addr, os.recover? f.child f.inner addr with
  | some a, some b => a.val.loc.allocation == b.val.loc.allocation &&
      a.val.loc.offset == b.val.loc.offset
  | _, _ => false

/-- The live object table is fixed during a memory-only invocation.
Raw grants remain mandatory independently of layout and provenance. -/
def runMemory (os : Objects) (g : Grants) (p : Tree (s.opaque .mem) α)
    (h : Heap) : Option (α × Heap) :=
  match p with
  | .done a => some (a, h)
  | .ask (.read c) (ptr, ()) next =>
    if c.live os ptr then
      ((readField c.value.val.erase ptr c.off).runMem g h).bind
        fun (v, h') => runMemory os g (next v) h'
    else none
  | .ask (.write c) (ptr, v, ()) next =>
    if c.live os ptr then
      ((writeField c.value.val.erase ptr c.off v).runMem g h).bind
        fun (_, h') => runMemory os g (next ()) h'
    else none

/-- Sufficient evidence to discharge the extra metadata checks for
all replies. No assumption about read or write grants is needed. -/
def AllLive (os : Objects) : Tree (s.opaque .mem) α → Prop
  | .done _ => True
  | .ask (.read c) a next => c.live os a.1 ∧ ∀ v, AllLive os (next v)
  | .ask (.write c) a next => c.live os a.1 ∧ AllLive os (next ())

/-- Helper contracts still check their own domains. A projection consults
the current world, including changes by any preceding helper. -/
def runHelpers (objects : W → Objects) (m : Model W E) :
    Tree (s.opaque .calls) α → Rel W E α
  | .done a => .ret a
  | .ask (.invoke site) a next =>
    (site.erase.call m a).bind fun r => runHelpers objects m (next r)
  | .ask (.first f) a next =>
    fun w tr r w' => f.live (objects w) a.1 ∧ runHelpers objects m (next a.1) w tr r w'

variable {ε : _root_.SSA.Eff}

open SQLite.CallsABI.Nominal (eraseArgs wrapRet eraseRet)

/-- Typed arguments and results, with pointer metadata checked independently
of the static sort. Returning pointer bits confers no access permission. -/
def Program.memoryResult (p : Program s .mem ε) (os : Objects) (g : Grants)
    (args : s.spec.self.sig.Args) (h : Heap) : Option (s.spec.self.sig.Ret × Heap) :=
  (runMemory os g (p.tree (eraseArgs _ args)) h).map (fun (v, h') => (wrapRet _ v, h'))

def Program.helperResult (p : Program s .calls ε) (os : W → Objects) (m : Model W E)
    (args : s.spec.self.sig.Args) : Rel W E s.spec.self.sig.Ret :=
  fun w tr r w' => runHelpers os m (p.tree (eraseArgs _ args)) w tr (eraseRet _ r) w'

def Program.pureResult (p : Program s .pure ε) (args : s.spec.self.sig.Args) :
    s.spec.self.sig.Ret :=
  wrapRet _ (forget (p.tree (eraseArgs _ args))).value

end Silmaril.SSA.SimpleProfiles.Nominal
