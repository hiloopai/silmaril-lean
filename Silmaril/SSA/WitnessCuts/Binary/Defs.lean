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

/-- An index on original inferences. Interleave paths from
`WitnessCuts` with identity simulations. The latter may use a different
invariant on the right and need no seed typing at the simulation's
stoup. The left round is ordinary λ_lab (possibly allocating) and the
square is a record comparison. -/
inductive Chain : Spine → {l k : sig.LTy} → LTyR (model N) Γ l →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | path {p L t u M} : Path p L t u M → Chain p L t u M
  | sim {p l k j} {K : LTyR (model N) Γ k} {M V : LTyR (model N) Γ j}
      {L : LTyR (model N) Γ l} {s : RTm (model N) Γ l (.lab k)}
      {t : Lbl sig Γ (.prod k j) j} {u : RTm (model N) Γ (.prod k j) (.lab j)}
      {m n : Mode} {φ ψ : Fx} :
      Proven (.lab m ((K.prod M).set .one) (embed (model N) t) (M.set φ)) →
      Proven (.lab n ((K.prod V).set .one) u (V.set ψ)) →
      Proven (.lab .tot (V.set .one) .stoup (M.set .one)) →
      Proven (.lab .part L (.fix s (embed (model N) t)) M) →
      Proven (.lab .part L (.fix s u) M) →
      Outer RecordRule (.eqLab (.prod K V)
        ((embed (model N) t).ssubst (.pair (.fst .stoup) (.snd .stoup))) u M) →
      Chain (.fix p .leaf) L (.fix s (embed (model N) t)) (.fix s u) M
  | symm {p L t u M} : Chain p L t u M → Chain p L u t M
  | trans {p L t u v M} : Chain p L t u M → Chain p L u v M → Chain p L t v M
  | sub {p L t u M V} : Chain p L t u M → SubD M V → Chain p L t u V
  | narrow {p L X t u M} : Chain p L t u M → SubD X L → Chain p X t u M
  | frame {p L t u M} : Chain p L t u M → (F : Assn (model N) Γ) →
      Chain p (L.star F) t u (M.star F)
  | effects {p L X t u M V} : Chain p L t u M →
      L.set .none = X.set .none → M.set .none = V.set .none → Chain p X t u V
  | fst {p L t u M V} : Chain p L t u (.prod M V) → Chain (.fst p) L (.fst t) (.fst u) M
  | snd {p L t u M V} : Chain p L t u (.prod M V) → Chain (.snd p) L (.snd t) (.snd u) V
  | pair {p q L t u r s M V} : Chain p L t u M → Chain q L r s V →
      Chain (.pair p q) L (.pair t r) (.pair u s) (.prod M V)
  | slet {p q L t u r s K M} : Chain p L t u K → Chain q K r s M →
      Chain (.slet p q) L (.slet t r) (.slet u s) M
  | fix {p q L t u r s K M} : Chain p L t u K → Chain q (.prod K M) r s M →
      Chain (.fix p q) L (.fix t r) (.fix u s) M

end SSA.WitnessCuts.Binary
