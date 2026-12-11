module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Targets

/-! # Determine the comparator from equations in the consumer's target model -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Profile
open Core
universe u
variable {w : Elaboration.World} {α : Type} {A : α → Ty 0} {a b c d : Ty 0}
  (P : Profile (Ground.fragment A) a b c d) (L : Inputs w) (z : Saved L)
  (I : ImportsTable (Ground.fragment A))
  (refs : ∀ e ∈ P.branches, e.refs ⊆ I.instances)

section
open HOL4.FromLem
variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  (g : Globals B (Ground.fragment A) S 0) (K : HOL4.KernelModel O)
  (std : @HOL4.FromLem.Standard _ w.types B K.families)

include refs in
theorem hol4_iff (ok : w.rules.isSome) (named : Ground.Named g I [])
    (aligned : P.Coordinates L (Ground.fromHOL4 K std g)) :
    (∀ e ∈ P.branches, (HOL4.kernelRoom O).Sat (.mk K) (e.hol4 g).lower) ↔
      P.cmp.value (Ground.fromHOL4 K std g) = sumAt L z a b c d :=
  Proofs.hol4_iff P L z I refs g K std ok named aligned
end

variable (locals : List (Ty 0)) (binders : ∀ e ∈ P.branches, e.domains ⊆ locals)
  (Z : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
  (E : Lem.ToHOL.AtomEquiv w.types (I.layout locals) Fin.elim0 Z.obj.as.object)

theorem isabelle_iff (ok : w.rules.isSome) (aligned : P.Coordinates L (Ground.fromIsabelle I locals Z E)) :
    (∀ e (h : e ∈ P.branches), Isabelle.Pure.Valid Z.obj.as (I.equation locals e (binders e h) (refs e h))) ↔
      P.cmp.value (Ground.fromIsabelle I locals Z E) = sumAt L z a b c d :=
  Proofs.isabelle_iff P L z I refs locals binders Z E ok aligned

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Profile
