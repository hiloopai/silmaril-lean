module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs

/-! The four pointer equations feeding the pinned Load 5 / Kill 4 pair.
These are translated term shapes, not Core values or a solver receipt. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Translated

open InitializedPointers Preexec

inductive PtrConst where
  | localBind -- `_486_502!79`, Kill operand
  | globalCreateBind -- `_493_495!72`
  | globalBind -- `?_483!71`
  | weakBind -- `_490_509!86`, Load operand
  deriving DecidableEq

inductive BaseConst where
  | globalBase -- `base_addr_1!93`
  | localBase -- `base_addr_2!94`
  deriving DecidableEq

/-- Only the forms used in the BindLet equations: pointer constants and
`ptr_pnvi` with a literal allocation ID and an address constant. -/
inductive PtrTerm where
  | const (name : PtrConst)
  | ptrPnvi (alloc : Int) (base : BaseConst)

/-- One interpretation for the whole pair. `base` is an SMT address index,
not a concrete Core address; an unsupported pointer observation is `none`. -/
structure Valuation where
  pointer : PtrConst → Option ObjectFields
  base : BaseConst → SameLoc.Address
  guard : ActionId → Bool
  hb : ActionId → ActionId → Bool

def PtrTerm.eval (v : Valuation) : PtrTerm → Option ObjectFields
  | .const s => v.pointer s
  | .ptrPnvi id base => some ⟨id, v.base base⟩

/-- One valuation satisfies the four producer equations. The pinned creation
sites supply `globalAlloc = 1` and `localAlloc = 2`; the aliases do not choose
an allocation or receive a pointer field independently. -/
structure Producers (v : Valuation) (globalAlloc localAlloc : Int) : Prop where
  localCreate : (PtrTerm.const .localBind).eval v = (PtrTerm.ptrPnvi localAlloc .localBase).eval v
  globalCreate : (PtrTerm.const .globalCreateBind).eval v = (PtrTerm.ptrPnvi globalAlloc .globalBase).eval v
  installGlobal : (PtrTerm.const .globalBind).eval v = (PtrTerm.const .globalCreateBind).eval v
  bindWeak : (PtrTerm.const .weakBind).eval v = (PtrTerm.const .globalBind).eval v

/-- Guard and directed HB observations used by the installed ordered pair.
No execution or HB computation is implicit in the term-shape theorem. -/
def Valuation.facts (v : Valuation) : PairFacts := ⟨4, v.guard 5, v.guard 4, v.hb 5 4⟩

end Silmaril.Cerberus.Bmc.InitializedLifetime.Translated
