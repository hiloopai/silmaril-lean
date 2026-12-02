module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Thms
public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder

open Standard Status

theorem accessCode_equation (value : Object) :
    accessCode value = eval Source.accessCodeFormals Source.accessCode (by decide) (fun _ => value) :=
  rfl

theorem key_equation (args : Fin 9 → Object) :
    key args = eval Source.keyFormals Source.key (by decide) args :=
  (TlbKey.key_equation (constructorArguments args)).trans
    (TlbKey.fast_equation (constructorArguments args)).symm

attribute [local irreducible] CacheLookup.readCache CacheLookup.honsAssocEqual Rip.logapp TlbKey.construct

/-- The certified key actual supplies the key consumed by the checked lookup/result chain. -/
theorem select_equation (linear : Object) (args : Fin 9 → Object) (state miss : Object) :
    selectResult linear args state miss = eval Source.selectFormals Source.select (by decide)
      ![linear, args 0, args 1, args 2, args 3, args 4, args 5, args 6, args 7, args 8, state, miss] := by
  rw [selectResult, key_equation, CacheLookup.select_equation]
  rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder
