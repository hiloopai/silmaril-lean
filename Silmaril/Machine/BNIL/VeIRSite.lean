module

public import Silmaril.Machine.BNIL.VeIRConfig
public import Silmaril.Machine.BNIL.VeIRLocals

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

def invokeLabel (i : Nat) : String := s!"i{i}"

inductive ReturnTo where
  | outer (i : Nat)
  | caller (base dst : Nat) (resumeAt : String)
  deriving DecidableEq

def ReturnTo.dest : ReturnTo → String
  | .outer i => invokeLabel (i+1)
  | .caller _ _ label => label

def ReturnTo.save (v : Word) : ReturnTo → List Write
  | .outer i => [(num (1 + i), v)]
  | .caller base dst _ => setLocal base dst v

/-- Call expansion is static. A loop can enter the same site repeatedly. -/
structure Site where
  name : String
  id : Nat
  inv : Nat
  base : Nat
  ret : ReturnTo
  ancestors : List Nat
  deriving DecidableEq

def rootSite (c : Config) (i : Nat) (call : Invocation) : Site :=
  ⟨invokeLabel i, call.target, i, c.output, .outer i, []⟩

def Site.fn (a : Site) (c : Config) : Function := c.p.functions[a.id]?.getD default

def Site.point (a : Site) (pc ix : Nat) : String := s!"{a.name}b{pc}s{ix}"

def Site.first (a : Site) (c : Config) : String :=
  a.point ((a.fn c).blocks[0]?.getD default).label 0

def Site.call (a : Site) (c : Config) (pc ix dst target : Nat) : Site :=
  ⟨a.point pc ix, target, a.inv, a.base + 2 * (a.fn c).locals,
   .caller a.base dst (a.point pc (ix+1)), a.id :: a.ancestors⟩

def Site.tail (a : Site) (c : Config) (pc target : Nat) : Site :=
  ⟨s!"{a.name}b{pc}t", target, a.inv, a.base + 2 * (a.fn c).locals,
    a.ret, a.id :: a.ancestors⟩

end Silmaril.Machine.BNIL.VeIR.Plan
