module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRender.Fragments

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem rendersFragment_iff (heap : Heap) (quoted : Bool) (value : Lists.Value)
    (out : Except Error FormatFragment) :
    RendersFragment heap quoted value out ↔ renderFragment heap quoted value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.rendersFragment_iff heap quoted value out

theorem packsFragments_iff (fragments : List FormatFragment) (out : Except Error Lists.Value) :
    PacksFragments fragments out ↔ packFragments fragments = out :=
  Proofs.Languages.Starlark.Functions.Builtins.packsFragments_iff fragments out

end Silmaril.Languages.Starlark.Functions.Builtins
