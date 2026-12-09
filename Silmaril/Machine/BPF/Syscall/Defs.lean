module

public import Silmaril.Machine.BPF.Syscall.Batch

/-! Pure bpf command dispatch. Errors retain observable state, user buffers
and in/out attribute fields. See `docs/projects/bpf/Syscall.md`. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Syscall
open Maps

/-- None means outside the profile. Nonnegative results are zero or an FD.
The separate attr buffer is assumed writable and disjoint from user data. -/
structure Response (α : Type) where
  store : Store
  mem : Memory
  attr : α
  rc : Option Int

abbrev Reply := Response Attr

def opened (s : Store) (mem : Memory) (a : Attr) : Result (Store × UInt32) → Reply
  | .error e => ⟨s, mem, a, e.status⟩
  | .ok (t, fd) => ⟨t, mem, a, some fd.toNat⟩

def permitted (ref : Fd) (m : State) (read write : Bool) : Bool :=
  (!read || ref.access != .wo) && (!write || (ref.access != .ro && !m.frozen))

/-- A destructive read commits before copying the result out. -/
def element (s : Store) (mem : Memory) (a : Attr) (fd : UInt32) (ref : Fd)
    (m : State) : Reply :=
  match m.syscall fd mem.read a with
  | .error e => ⟨s, mem, a, e.status⟩
  | .ok r =>
    let t := s.save ref.id r.state
    match r.write with
    | none => ⟨t, mem, a, some 0⟩
    | some (addr, bs) => match mem.write addr bs with
      | none => ⟨t, mem, a, Error.fault.status⟩
      | some out => ⟨t, out, a, some 0⟩

def byFd (cfg : Platform) (s : Store) (mem : Memory) (a : Attr) (fd : UInt32)
    (read write : Bool) : Reply :=
  match s.resolve fd with
  | none => ⟨s, mem, a, Error.badFd.status⟩
  | some (ref, m) =>
    if !permitted ref m read write then ⟨s, mem, a, Error.perm.status⟩
    else match a with
      | .batch op b =>
        let p := batch m mem op b (cfg.bucket ref.id)
        ⟨s.save ref.id p.map, p.mem, .batch op { b with count := p.count.toUInt32 }, p.rc⟩
      | _ => element s mem a fd ref m

def invoke (cfg : Platform) (s : Store) (mem : Memory) (a : Attr) : Reply :=
  match a with
  | .create c => opened s mem a (s.create c cfg.cpus)
  | .fdById id _ flags => opened s mem a (s.openId cfg.admin id flags)
  | .nextId start _ =>
    match s.nextId cfg.admin start with
    | .error e => ⟨s, mem, a, e.status⟩
    | .ok id => ⟨s, mem, .nextId start id, some 0⟩
  | .lookup e => byFd cfg s mem a e.fd true false
  | .update e => byFd cfg s mem a e.fd false true
  | .lookupDelete e => byFd cfg s mem a e.fd true true
  | .delete fd _ | .freeze fd => byFd cfg s mem a fd false true
  | .nextKey fd .. => byFd cfg s mem a fd true false
  | .batch op b =>
    byFd cfg s mem a b.fd (op == .lookup || op == .lookupDelete) (op != .lookup)

def wire (r : Reply) (padding : Nat) : Response Bytes :=
  ⟨r.store, r.mem, r.attr.encode ++ List.replicate padding 0, r.rc⟩

/-- Canonical complete prefixes with optional zero extension. Structural
rejection has no effects. Return the rewritten bytes, including on errno. -/
def invokeBytes (cfg : Platform) (s : Store) (mem : Memory) (cmd : UInt32)
    (bs : Bytes) : Option (Response Bytes) := do
  let a ← Attr.decode cmd bs
  guard (bs.take a.extent == a.encode)
  return wire (invoke cfg s mem a) (bs.length - a.extent)

end Silmaril.Machine.BPF.Syscall
