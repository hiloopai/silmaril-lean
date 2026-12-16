module

public import Silmaril.SSA.WitnessCuts.Thms

/-! # Combining two label derivations in Neel Krishnaswami's refined SSA

New indices for proofs of the original binary record equation. See the [guide](README.md).
-/

@[expose] public section
namespace SSA.WitnessCuts.Binary
open Ref SSA.Std BasePreservation.Escape RecordDerivations
open Conservativity.Sequential (embed)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Match two normalized comparisons by inspecting only their *final*
endpoints. At each changed loop one round must be nonallocating.
At a stoup let the same test applies only if the first operand changes.
The side can vary. Identical or unconditionally convertible subterms
require no alignment below them. -/
inductive Match : Spine → Spine → {l k : sig.LTy} →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → Prop
  | same {p q t} : Match p q t t
  | ordinary {p q t u} : LEqv t u → Match p q (embed (model N) t) (embed (model N) u)
  | beta {p q t u} : BaseStructure.LabBeta t u → Match p q t u
  | revBeta {p q t u} : BaseStructure.LabBeta u t → Match p q t u
  | record {t u} : Match .leaf .leaf t u
  | fst {p q t u} : Match p q t u → Match (.fst p) (.fst q) (.fst t) (.fst u)
  | snd {p q t u} : Match p q t u → Match (.snd p) (.snd q) (.snd t) (.snd u)
  | pair {p q a b t u r s} : Match p q t u → Match a b r s →
      Match (.pair p a) (.pair q b) (.pair t r) (.pair u s)
  | slet {p q a b t u r s} : Match p q t u → Match a b r s →
      (t = u ∨ Nonallocating r ∨ Nonallocating s) →
      Match (.slet p a) (.slet q b) (.slet t r) (.slet u s)
  | fix {p q a b t u r s} : Match p q t u → Match a b r s →
      (Nonallocating r ∨ Nonallocating s) →
      Match (.fix p a) (.fix q b) (.fix t r) (.fix u s)

end SSA.WitnessCuts.Binary
