module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs
public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Shallow.Defs

/-! # Clients of the PPC compatibility shifts -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility
open Core Elaboration

abbrev shift (o : Shift) := Symbol.compat32 (.shift o)
abbrev ty : Ty 0 := (shift .right).scheme.body
abbrev Binding (w : World) (k : Key) := Library.Lists.Inline.Check.Symbol w k ty

variable {w : World} {k : Key}

/-- The word is the inner binder and the count is the outer binder. -/
def flipped (x : Binding w k) : Body w.frag ⟨0, ty⟩ :=
  .lam (.lam (.app (.app (Library.Lists.Inline.lift x.term) (.var 0)) (.var 1)))

variable {t : Surface.Target} (p : Standard.Prepared t)
  {r : Rules} {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

/-- The combined policy agrees with Standard at the selected compatibility shifts. -/
def Delegates (r : Rules) : Prop :=
  ∀ w s l x a pub v,
    (∃ o, find? t (s.key x.val) = some (shift o) ∧ pub = (shift o).publication) →
    (r.declaration w s ⟨l, .spec x none a⟩ pub v ∨
      ∃ cs, r.declarationStep w s ⟨l, .spec x none a⟩ pub v cs) →
    (p.rules.declaration w s ⟨l, .spec x none a⟩ pub v ∨
      ∃ cs, p.rules.declarationStep w s ⟨l, .spec x none a⟩ pub v cs)

/-- Read the named function from the final runtime over the fixed-width carriers. -/
def read (x : Shallow.Value b k ⟨0, ty⟩) : BitVec 32 → BitVec 32 → BitVec 32 :=
  b.world.runtimeAt (b.files.extension.types_eq.trans p.machine.eq_types.symm) _ x.symbol Fin.elim0

structure Client (o : Shift) (k : Key) where
  binding : Shallow.Value b k ⟨0, ty⟩
  saved : (b.world.bodyAt binding.key).isSome
  equation : ∀ count x, read p b binding count x = o.run x count.toNat

end Silmaril.Logic.Lem.Library.Word.Compatibility
