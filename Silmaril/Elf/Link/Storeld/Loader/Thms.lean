module

public import Silmaril.Elf.Link.Storeld.Loader.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Loader.Stub

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

open Silmaril.X86
open Silmaril.X86.Link (Blob)
open Silmaril.Process (Memory)
open Silmaril.Machine.Execution (run)

theorem Image.CodeAt.loaded {im : Image} {b : Blob} {base : Word} {mem : Memory}
    {off : Nat} {code : List Byte} (listing : im.CodeAt b off code)
    (resident : im.Resident b base mem) (nonempty : 0 < code.length) :
    Ext.Loaded mem (base + BitVec.ofNat 64 off) code :=
  Silmaril.Proofs.Elf.Link.Storeld.code_loaded resident listing nonempty

/-- The stub retires exactly two or three deterministic Open9 steps. The result
updates only RIP, r11 and the documented ADD flags, keeping RSP and memory. -/
theorem StoreldResident.stub_run {c : Closure} {i j : c.Index} {s : Stub} {m : MState}
    (image : StoreldResident c m) (valid : s.Valid (c.node i).image (c.node i).file)
    (edge : c.resolve i s.imported.slot = some j)
    (pc : m.core.rip = (c.node i).base + BitVec.ofNat 64 s.offset) :
    run Open9.step s.steps m = some (s.result (c.node j).base m) :=
  Silmaril.Proofs.Elf.Link.Storeld.stub_run image valid edge pc

theorem StoreldLoaded.stub_run {c : Closure} {i j : c.Index} {s : Stub} {m : MState}
    (loaded : StoreldLoaded c m) (valid : s.Valid (c.node i).image (c.node i).file)
    (edge : c.resolve i s.imported.slot = some j)
    (pc : m.core.rip = (c.node i).base + BitVec.ofNat 64 s.offset) :
    run Open9.step s.steps m = some (s.result (c.node j).base m) :=
  loaded.resident.stub_run valid edge pc

end Silmaril.Elf.Link.Storeld
