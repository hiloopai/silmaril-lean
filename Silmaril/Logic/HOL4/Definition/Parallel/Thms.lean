module

public import Silmaril.Logic.HOL4.Definition.Parallel.Defs
import Silmaril.Proofs.Logic.HOL4.Definition.Parallel

public section

/-! # Independent definitions in a single HOL kernel model -/

namespace Silmaril.Logic.HOL4.Definition

variable {O : TypeOps} {S : Signature O} {I : Type} (ds : I → Definition S)

/-- Every parent model extends to a single model with the prescribed
reduct at each child. Distinct names prevent incompatible assignments. -/
theorem parallel_models (M : Model S) (distinct : Function.Injective (fun i => (ds i).key)) :
    ∃ K : KernelModel O, K.restrict S = M ∧ ∀ i, K.restrict (ds i).target = (ds i).expand M :=
  Proofs.Logic.HOL4.parallel_models ds M distinct

/-- Adding all ground equations preserves and reflects consequence for
the entire parent language, including when the index type is empty. -/
theorem parallel_conservative (distinct : Function.Injective (fun i => (ds i).key))
    (E : Set (Sentence S)) (p : Sentence S) :
    (kernelRoom O).Entails (parallelTheory ds E) p.lower ↔ (room S).Entails E p :=
  Proofs.Logic.HOL4.parallel_conservative ds distinct E p

end Silmaril.Logic.HOL4.Definition
