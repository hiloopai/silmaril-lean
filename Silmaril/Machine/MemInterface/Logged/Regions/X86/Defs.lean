module

public import Silmaril.Machine.MemInterface.Logged.Regions.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs

/-! # Independent x86-TSO flushes at request boundaries -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Logged.Regions.X86

open V2.X86 V2.X86.Bridge Silmaril.X86.MemoryModel.Tso

variable {Tid Y : Type} [DecidableEq Tid]

/-- The same command policy as `xTsoHandler`, with one XStep on success.
A read abort checks the current buffered view and changes nothing. -/
def issue (t : Tid) :
    (c : V2.Cmd x86Config) → XState Tid → V2.Reply x86Config c → XState Tid → Prop
  | .read n 0 req, s, r, s' =>
      req.accessKind.isStandalone = true ∧
        match r with
        | .ok v => XStep s (.load t req.address.toNat (readResultToBytes n v)) s'
        | .error () => readView s t req.address.toNat n = none ∧ s' = s
  | .write n 0 req data _, s, r, s' =>
      req.accessKind.isStandalone = true ∧ r = .ok () ∧
        XStep s (.store t req.address.toNat (dataToBytes n data)) s'
  | .barrier .mfence, s, (), s' => XStep s (.fence t) s'
  | _, _, _, _ => False

/-- A reply or a single independent FIFO flush. -/
abbrev Independent := WithSilent (I := x86Interface) (Tid := Tid) (Y := Y) issue XFlush

/-- The existing weak handler extended with flush-only steps, even on an empty trace. -/
abbrev Weak := WithSilent (I := x86Interface) (Tid := Tid) (Y := Y) xTsoHandler XFlush

end Silmaril.Machine.MemInterface.Logged.Regions.X86
