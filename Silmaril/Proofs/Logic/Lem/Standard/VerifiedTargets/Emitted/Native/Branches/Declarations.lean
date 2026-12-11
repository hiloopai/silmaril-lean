module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Branches.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Branches.HOL4
import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Defs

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

example : declared (P B fresh).library (sig B fresh) = false := rfl
example : ((table false).declared? (P B fresh).library (signature B fresh) (ref .map)
    (fun _ _ => .ind)).isNone := rfl

end Options

namespace Order
private def head : HOL4.QName := ⟨"ternaryComparisons", "ordering"⟩
variable (fresh : O head = none)

private def pin : B.Pin :=
  ⟨⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩, head,
    by decide, by decide, by decide, by decide, fresh⟩

variable (arity : O head = some 0)

private def ordering {n} : HOL4.Ty O n :=
  .op head 0 arity (by decide)

private def tagScheme : HOL4.Scheme O := ⟨0, ordering arity, fun i => i.elim0⟩

private def elim : HOL4.Scheme O :=
  ⟨1, .arr (ordering arity) (.arr (.var 0) (.arr (.var 0) (.arr (.var 0) (.var 0)))),
    by change ∀ i : Fin 1, i ∈ [0, 0, 0, 0]; decide⟩

private def signature (other : HOL4.Signature O) (includeGenerated : Bool) : HOL4.Signature O where
  lookup q := if q.external then
    match q.thy, q.name with
    | "ternaryComparisons", "LESS" | "ternaryComparisons", "EQUAL" | "ternaryComparisons", "GREATER" =>
      some (tagScheme arity)
    | "ternaryComparisons", "ordering_CASE" => some (elim arity)
    | "lem_basic_classes", "ordering_cases" => if includeGenerated then some (elim arity) else none
    | _, _ => other.lookup q
    else none
  external q _ e := by by_contra h; simp [h] at e

example : declared (pin B fresh).library (signature rfl (.empty _) false) = false := rfl

end Order

namespace Joint

private def theories (S : HOL4.Signature O) (names : List String) : HOL4.Signature O where
  lookup q := if q.thy ∈ names then S.lookup q else none
  external q s h := by split at h; exact S.external q s h; cases h

private theorem theories_le (S : HOL4.Signature O) (names : List String) : theories S names ≤ S := by
  intro q s h; unfold theories at h; dsimp at h
  split at h; exact h; cases h

public theorem Proofs.availableParts :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (U V S : HOL4.Signature O),
      B.Separated ∧ Order.declared B S ∧ Options.declared B S ∧
      U ≤ S ∧ V ≤ S ∧ Order.declared B U ∧ Options.declared B V ∧
      Options.declared B U = false ∧ Order.declared B V = false := by
  obtain ⟨_, B, h, _, free⟩ := exists_library_fresh 0
  let o := Order.pin B (free Order.head (by decide))
  have fresh : o.ops HOL4.FromLem.Datatype.Maybe.head = none := free _ (by decide)
  let m := HOL4.FromLem.Datatype.Maybe.pin o.library fresh
  let S := Order.signature (O := m.ops) rfl (Options.signature o.library fresh) true
  let U := theories S ["ternaryComparisons", "lem_basic_classes"]
  let V := theories S ["option", "combin"]
  exact ⟨_, _, U, V, S, m.separated (o.separated h), rfl, rfl, theories_le _ _, theories_le _ _,
    rfl, rfl, rfl, rfl⟩

variable {D : Core.TypeModel} (S : HOL4.Signature O)
  (l : Order.X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) (m : Options.X D ≃ Option Bool)

public theorem Proofs.hol4Parts {U V : HOL4.Signature O} (h : U ≤ S) (k : V ≤ S)
    (sep : B.Separated) (ord : Order.declared B U) (opt : Options.declared B V) :
    ∃ K : HOL4.KernelModel O, @HOL4.FromLem.Standard _ D B K.families ∧
      (∀ r ∈ (Order.table false).instances,
        Globals.AgreesAt (Order.declaredGlobals B U) (Order.model l) (K.restrict U) Fin.elim0 r) ∧
      (∀ r ∈ (Options.table false).instances,
        Globals.AgreesAt (Options.declaredGlobals B V) (Options.model m) (K.restrict V) Fin.elim0 r) := by
  let a : HOL4Batch D B U := ⟨_, _, _, _, _, Order.named B U ord, fun N _ => Order.nativeLogic B U l N⟩
  let c : HOL4Batch D B V := ⟨_, _, _, _, _, Options.named B V opt, Options.nativeLogic B V m⟩
  have distinct : (Ground.externalNames (Order.table false) Order.primitive ++
      Ground.externalNames (Options.table false) Options.primitive).Nodup := by decide +kernel
  obtain ⟨r, o, dis⟩ := List.nodup_append.mp distinct
  have cross : a.Compatible c := fun x hx y hy e =>
    False.elim (dis _ (Ground.name_mem _ hx) _ (Ground.name_mem _ hy) (congrArg Prod.fst e))
  let sig := Bool.rec (motive := fun _ => HOL4.Signature O) V U
  let b := Bool.rec (motive := fun i => HOL4Batch D B (sig i)) c a
  have inc : ∀ i, sig i ≤ S := Bool.rec k h
  have ok : ∀ i j, (b i).Compatible (b j) := by
    rintro (_|_) (_|_)
    · exact c.compatible_self (Ground.injective B _ o)
    · exact cross.symm
    · exact cross
    · exact a.compatible_self (Ground.injective B _ r)
  obtain ⟨H, std⟩ := realize_types sep D
  obtain ⟨K, rfl, agree⟩ := HOL4Batch.realizeAt b inc (fun _ => std) ok
  exact ⟨K, std, agree true, agree false⟩

end Joint

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
