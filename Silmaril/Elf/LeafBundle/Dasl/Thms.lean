module

public import Silmaril.Elf.LeafBundle.Dasl.Defs
import Silmaril.Proofs.Elf.LeafBundle.Dasl.Sound

public section

namespace Silmaril.Elf.LeafBundle.Dasl

theorem relates_runtime {artifact entries decl target} :
    Relates artifact entries decl target → Observes artifact entries decl target :=
  Proofs.Elf.LeafBundle.Dasl.relates_runtime

theorem sound {name artifact entries offers} : (semantics name artifact entries offers).Sound :=
  fun _ _ _ _ _ _ _ => relates_runtime

end Silmaril.Elf.LeafBundle.Dasl
