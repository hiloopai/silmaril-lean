module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.HOL4
import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Thms

/-! # The declaration checks at the actual Boolean instances -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open HOL4.FromLem

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O)

namespace Options
open HOL4.FromLem.Datatype.Maybe
variable (fresh : O head = none)
private abbrev P := pin B fresh

-- Use the existing polymorphic NONE, SOME and option_CASE declarations.
private def identity : HOL4.Scheme (P B fresh).ops :=
  ⟨1, .arr (.var 0) (.var 0), by change ∀ i : Fin 1, i ∈ [0, 0]; decide⟩

private def tagScheme : HOL4.Scheme (P B fresh).ops :=
  ⟨1, .arr (optionTy B fresh (.var 0)) .bool, by change ∀ i : Fin 1, i ∈ [0]; decide⟩

private def mapper : HOL4.Scheme (P B fresh).ops :=
  ⟨2, .arr (.arr (.var 0) (.var 1)) (.arr (optionTy B fresh (.var 0)) (optionTy B fresh (.var 1))),
    by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1]; decide⟩

private def binder : HOL4.Scheme (P B fresh).ops :=
  ⟨2, .arr (optionTy B fresh (.var 0)) (.arr (.arr (.var 0) (optionTy B fresh (.var 1))) (optionTy B fresh (.var 1))),
    by change ∀ i : Fin 2, i ∈ [0, 0, 1, 1]; decide⟩

private def signature : HOL4.Signature (P B fresh).ops where
  lookup q := if q.external then
    match q.thy, q.name with
    | "combin", "I" => some (identity B fresh)
    | "option", "IS_SOME" | "option", "IS_NONE" => some (tagScheme B fresh)
    | "option", "OPTION_MAP" => some (mapper B fresh)
    | "option", "OPTION_BIND" => some (binder B fresh)
    | _, _ => (sig B fresh).lookup q
    else none
  external q _ e := by by_contra h; simp [h] at e

public theorem available : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
    B.Separated ∧ declared B S := by
  obtain ⟨_, B, h, fresh⟩ := HOL4.FromLem.Datatype.Maybe.available
  exact ⟨_, _, signature B fresh, (P B fresh).separated h, rfl⟩

example : declared (P B fresh).library (sig B fresh) = false := rfl
example : ((table false).declared? (P B fresh).library (signature B fresh) (ref .map)
    (fun _ _ => .ind)).isNone := rfl

/-- Joint witness for the named operations and the branch equations. -/
public theorem exists_model {D : Core.TypeModel} (e : X D ≃ Option Bool) :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
      declared B S ∧ @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (table false).instances, Globals.AgreesAt (declaredGlobals B S) (model e) (K.restrict S) Fin.elim0 r) ∧
      ∀ b ∈ equations false, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (declaredGlobals B S)).lower := by
  obtain ⟨O, B, S, sep, ok⟩ := Options.available
  obtain ⟨K, std, same⟩ := consistent B S e ok sep
  exact ⟨O, B, S, K, ok, std, same, (specifies e false).hol4_of_agrees _ K std _ same⟩

end Options

namespace Order
private def head : HOL4.QName := ⟨"ternaryComparisons", "ordering"⟩
variable (fresh : O head = none)

private def pin : B.Pin :=
  ⟨⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩, head,
    by decide, by decide, by decide, by decide, fresh⟩

private def ordering {n} : HOL4.Ty (pin B fresh).ops n :=
  .op head 0 rfl (by decide)

private def tagScheme : HOL4.Scheme (pin B fresh).ops := ⟨0, ordering B fresh, fun i => i.elim0⟩

private def elim : HOL4.Scheme (pin B fresh).ops :=
  ⟨1, .arr (ordering B fresh) (.arr (.var 0) (.arr (.var 0) (.arr (.var 0) (.var 0)))),
    by change ∀ i : Fin 1, i ∈ [0, 0, 0, 0]; decide⟩

private def signature (includeGenerated : Bool) : HOL4.Signature (pin B fresh).ops where
  lookup q := if q.external then
    match q.thy, q.name with
    | "ternaryComparisons", "LESS" | "ternaryComparisons", "EQUAL" | "ternaryComparisons", "GREATER" =>
      some (tagScheme B fresh)
    | "ternaryComparisons", "ordering_CASE" => some (elim B fresh)
    | "lem_basic_classes", "ordering_cases" => if includeGenerated then some (elim B fresh) else none
    | _, _ => none
    else none
  external q _ e := by by_contra h; simp [h] at e

example : declared (pin B fresh).library (signature B fresh false) = false := rfl

public theorem available : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O),
    B.Separated ∧ declared B S := by
  obtain ⟨_, B, h, _, free⟩ := exists_library_fresh 0
  let fresh := free head (by decide)
  exact ⟨_, _, signature B fresh true, (pin B fresh).separated h, rfl⟩

/-- Joint witness for the named operations and the branch equations. -/
public theorem exists_model {D : Core.TypeModel} (e : X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
      declared B S ∧ @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (table false).instances, Globals.AgreesAt (declaredGlobals B S) (model e) (K.restrict S) Fin.elim0 r) ∧
      ∀ b ∈ equations false, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (declaredGlobals B S)).lower := by
  obtain ⟨O, B, S, sep, ok⟩ := Order.available
  obtain ⟨K, std, same⟩ := consistent B S e ok sep
  exact ⟨O, B, S, K, ok, std, same, (specifies e false).hol4_of_agrees _ K std _ same⟩

end Order

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
