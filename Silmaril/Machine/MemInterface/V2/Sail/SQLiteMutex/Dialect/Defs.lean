module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Models
public import Silmaril.Machine.MemInterface.Partial.Defs
public import Silmaril.SSA.SimpleProfiles.Syntax
public import Silmaril.SSA.MemoryDialects.Defs

/-!
# SQLite and byte memory in Neel Krishnaswami's typed λ_iter

Use the existing acyclic SSA interpreter. Lower each effect at its issue
point, with checked pointer encoding and a partial decoder for memory aborts.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect

open Silmaril.SSA SimpleProfiles V2.X86
open SQLite.CallsABI (Sig)

inductive Prim where
  | alloc | enter | attempt | leave | free
  | load | store | fence
  deriving DecidableEq, Repr

def Prim.sig : Prim → Sig
  | .alloc => ⟨[.i32], some .ptr⟩
  | .enter | .leave | .free => ⟨[.ptr], none⟩
  | .attempt => ⟨[.ptr], some .i32⟩
  | .load => ⟨[.ptr], some .i8⟩
  | .store => ⟨[.ptr, .i8], none⟩
  | .fence => ⟨[], none⟩

abbrev dialect : SimpleProfiles.Dialect := ⟨Prim, Prim.sig⟩

/-- Placement of ghost names in pointer bits. Zero is always NULL.
A proposed allocation result must decode to the original lifetime. -/
structure Layout where
  key : BitVec 64 → Nat
  addr : Nat → BitVec 64

def Layout.decode (l : Layout) (p : BitVec 64) : Handle :=
  if p = 0 then none else some (l.key p)

def Layout.encode (l : Layout) (h : Handle) : Option (BitVec 64) :=
  let p := h.elim 0 l.addr
  if l.decode p = h then some p else none

/-- Example only. The round-trip check rejects overflow and null collisions. -/
def sequential : Layout := ⟨fun p => p.toNat - 1, fun k => BitVec.ofNat 64 (k + 1)⟩

/-- One typed request with a partial result conversion. -/
structure Request (I : Interface.{0, 0}) (R : Type) where
  cmd : I.Cmd
  result : I.Reply cmd → Option R

abbrev Lower (d : SimpleProfiles.Dialect) (I : Interface.{0, 0}) :=
  (op : d.Op) → (d.sig op).Args → Request I (d.sig op).Ret

def lower (l : Layout) : Lower dialect interface
  | .alloc, (id, _) => ⟨.inr (.alloc id.toInt), l.encode⟩
  | .enter, (p, _) => ⟨.inr (.enter (l.decode p)), some⟩
  | .attempt, (p, _) => ⟨.inr (.attempt (l.decode p)), fun r => some (BitVec.ofInt 32 r.code)⟩
  | .leave, (p, _) => ⟨.inr (.leave (l.decode p)), some⟩
  | .free, (p, _) => ⟨.inr (.free (l.decode p)), some⟩
  | .load, (p, _) => ⟨.inl (.read 1 0 ⟨readAcc, p, ()⟩), fun
      | .ok r => some (r.bytes 0).toBitVec
      | .error _ => none⟩
  | .store, (p, v, _) =>
      ⟨.inl (.write 1 0 ⟨writeAcc, p, ()⟩ (fun _ => UInt8.ofBitVec v) Fin.elim0), fun
        | .ok () => some ()
        | .error _ => none⟩
  | .fence, _ => ⟨.inl (.barrier .mfence), some⟩

variable {d : SimpleProfiles.Dialect} {I : Interface.{0, 0}} {T S E A : Type}

/-- Package SSA operations together with their dynamic operands. -/
abbrev calls (d : SimpleProfiles.Dialect) : Interface where
  Cmd := Σ op : d.Op, (d.sig op).Args
  Reply c := (d.sig c.1).Ret

/-- The adapter is a morphism in the existing partial-interface category.
It sends every request and can reject a reply independently. -/
def adapter (f : Lower d I) : Interface.PartialHom (calls d) I where
  request c b := b = (f c.1 c.2).cmd
  reply c b r x := ∃ h : b = (f c.1 c.2).cmd, (f c.1 c.2).result (h ▸ r) = some x
  support h := h.choose
  request_unique h k := h.trans k.symm
  reply_unique h k := by
    obtain ⟨_, h⟩ := h
    obtain ⟨_, k⟩ := k
    exact Option.some.inj (h.symm.trans k)

/-- A residual SSA tree is the local control. Interleave these programs to
schedule multiple threads. An unanswered request leaves its tree unchanged. -/
inductive Issue (f : Lower d I) : Tree d A → (c : I.Cmd) → I.Reply c → Tree d A → Prop where
  | ask (op) (args) (k) (r) (x) (decode : (f op args).result r = some x) :
      Issue f (.ask op args k) (f op args).cmd r (k x)

def program (f : Lower d I) (issuer : T) : Control.Program I T (Tree d A) where
  silent _ _ _ := False
  issue q t c r q' := t = issuer ∧ Issue f q c r q'

/-- Direct interpretation of a finite SSA effect tree under any Sail
handler. Independent propagation is possible even at return. -/
inductive Eval (f : Lower d I) (H : Control.Handler I T E S) (env : S → S → Prop)
    (t : T) : Tree d A → S → List E → A → S → Prop where
  | done (v s) : Eval f H env t (.done v) s [] v s
  | env {q s u es v w} : env s u → Eval f H env t q u es v w → Eval f H env t q s es v w
  | ask {op args k s r e u x es v w} :
      H t (f op args).cmd r e s u → (f op args).result r = some x →
      Eval f H env t (k x) u es v w → Eval f H env t (.ask op args k) s (e :: es) v w

/-! ## The separate SSA lock lifecycle protocol -/

def lock : Slot Nat → MemoryDialects.Lock
  | .unused => .unused
  | .retired => .destroyed
  | .idle _ => .free
  | .held _ t _ => .held t

/-- Keep thread lifecycle and cell kinds. Install all preexisting static locks. -/
def control (c : MemoryDialects.Control) (s : State Nat) : MemoryDialects.Control :=
  { c with lock := fun k => lock (s.slot k) }

def lifecycle {s : State Nat} {t : Nat} : Edit s t → Option MemoryDialects.Sync
  | .create .. => some (.newLock s.next)
  | .retire k .. => some (.destroy k)
  | .acquire k .. => some (.acquire k)
  | .release k .. => some (.release k)
  | .keep | .depth .. => none

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect
