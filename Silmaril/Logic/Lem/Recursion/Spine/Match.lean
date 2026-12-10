module

public import Silmaril.Logic.Lem.Recursion.Spine.Equations
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Pattern.Primitives.Thms

/-! # Ordered patterns for the curried list split -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)
    {I : TypeModel} [Observations] (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)

/-- An arm returns a function of all the original parameters. These
labels are internal to the list split. The checked head function
performs the remaining pattern match in the original lexical scope. -/
def Origin.matrix :
    List (Lem.Pattern.Clause (N.sum Lem.Pattern.Primitives.model) [] (.list o.elt) o.sig.result) :=
  let D : Includes (N.sum Lem.Pattern.Primitives.model) Data.model := ⟨(w.data.comp Hom.left).comp Hom.left, std⟩
  let P : Includes (N.sum Lem.Pattern.Primitives.model) Lem.Pattern.Primitives.model := ⟨Hom.right, rfl⟩
  [⟨.via (.nil P o.elt) .wild, by exact List.nodup_nil, o.arms.nil.map Hom.left⟩,
   ⟨Pat.cons D P (.bind "head") (.bind "tail"), by
      change ["tail", "head"].Nodup
      decide, o.arms.cons.map Hom.left⟩]

open Lem.Pattern (Locals First Covers)
open Lem.Pattern.Linker (Profile Imports SameScope Aligned bodies)

/-- Head matching accounts for each source row, in order, at its
original lexical scope. The result at every candidate function is
the first matching value, with the focused argument restored. -/
def Origin.HeadMatches (P : Profile) : Prop :=
  ∃ (v : Elaboration.World) (e : Elaboration.Extension v w)
    (lib : Imports v.frame) (h : P.Evidence v.frame),
    letI := v.types
    letI : @Observations v.types := P.observations h
    ∃ (l : Locals o.sig.params.length)
      (scope : SameScope l [Source.name b, o.split.tl] ((one (.list o.elt)).push o.sig.result))
      (cs : List (Lem.Pattern.Clause v.runtime l o.elt (o.pos.stepType o.split.reuses))),
      Aligned (P.resolver h lib s.visible o.sig.params) o.split.heads cs ∧ Covers cs ∧
      (∀ c ∈ bodies (ps := o.sig.params) o.split.heads cs,
        Elaboration.Lowers w s.visible o.sig.params c.locals c.ctx c.node c.type (c.term.map e.hom).erase) ∧
      ∀ δ (f : Val δ o.sig.result) x xs,
        let ρ := ((emptyEnv δ).push (a := .list o.elt) xs).push f
        ∃ i y, First δ (scope.env δ ρ) x cs i y ∧
          o.value (w.runtimeAt e.types_eq) δ f (x :: xs) = o.pos.restoreValue o.split.reuses y

end Silmaril.Logic.Lem.Recursion.Spine
