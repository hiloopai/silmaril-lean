module

public import Silmaril.SSA.Refinement.RunBind.PrivateNames.Thms
public import Silmaril.SSA.Refinement.IndexedPosts.Thms
import Silmaril.Proofs.SSA.Refinement.RunBind.PrivateNames.Separation

/-! Silmaril applies the private-name observation on Neel Krishnaswami's N5
to the choice of an intermediate assertion for sequencing. -/

public section

namespace SSA.Refinement.RunBind.Example

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

/-- An indexed intermediate assertion works, but **every** independent
choice fails. The last program just returns. The final post is monotone
and equivariant. A completed N5 run exists by `Outbox.N5.ends`. -/
theorem private_intermediate (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let sem := Std.Fml.sem (𝔸 := A)
    let Q := IndexedPosts.atLeast (D.card + 1)
    let Sp := fun _ => ∅
    let d : PUnit → Outbox.N5.Code A := Tree.ret
    let p := part l (.num 0)
    ValidRuns M sem (resumeAt M sem Q Sp d) Sp D (wide l) p ∧
      ¬ ValidRuns M sem (fun _ => uniformPost M sem Q Sp d D) Sp D (wide l) p :=
  Proofs.private_intermediate hl

end SSA.Refinement.RunBind.Example
