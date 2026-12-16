module

public import Silmaril.SSA.WitnessCuts.Clients.Thms

/-! # Aligning label cuts in Neel Krishnaswami's refined SSA

New proof indices for *ssa-v2* §1.9. See the [guide](README.md).
-/

@[expose] public section
namespace SSA.WitnessCuts
open Ref SSA.Std BaseStructure RecordDerivations BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Congruences exposed across a chain of label equations. At a leaf there
need be no common syntax. An independent leaf instead keeps known witness-free
boundaries and admits all loop rules. -/
inductive Spine where
  | leaf
  | independent
  | fst (p : Spine)
  | snd (p : Spine)
  | pair (p q : Spine)
  | slet (p q : Spine)
  | fix (p q : Spine)

/-- Inspect only the second operand of each exposed stoup let or fix.
Apply this test only to the two final endpoints. -/
def Spine.clients : Spine → {l k : sig.LTy} → RTm (model N) Γ l (.lab k) → Prop
  | .fst p, _, _, .fst t | .snd p, _, _, .snd t => p.clients t
  | .pair p q, _, _, .pair t s => p.clients t ∧ q.clients s
  | .slet p q, _, _, .slet t s | .fix p q, _, _, .fix t s =>
      p.clients t ∧ q.clients s ∧ Nonallocating s
  | _, _, _, _ => True

/-- Original label inferences with a common choice of where to stop
decomposing congruences. All contracts, recursive invariants, frames,
grades and intermediate programs may vary through transitivity. -/
inductive Path : Spine → {l k : sig.LTy} → LTyR (model N) Γ l →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | record {L t u M} : Outer RecordRule (.eqLab L t u M) → Path .leaf L t u M
  | independent {L t u M} : Omits t → Omits u → Scoped (.eqLab L t u M) → Path .independent L t u M
  | refl {p L t M} : Proven (.lab .part L t M) → Path p L t t M
  | symm {p L t u M} : Path p L t u M → Path p L u t M
  | trans {p L t u v M} : Path p L t u M → Path p L u v M → Path p L t v M
  | sub {p L t u M V} : Path p L t u M → SubD M V → Path p L t u V
  | narrow {p L X t u M} : Path p L t u M → SubD X L → Path p X t u M
  | frame {p L t u M} : Path p L t u M → (F : Assn (model N) Γ) →
      Path p (L.star F) t u (M.star F)
  | effects {p L X t u M V} : Path p L t u M →
      L.set .none = X.set .none → M.set .none = V.set .none → Path p X t u V
  | fst {p L t u M V} : Path p L t u (.prod M V) → Path (.fst p) L (.fst t) (.fst u) M
  | snd {p L t u M V} : Path p L t u (.prod M V) → Path (.snd p) L (.snd t) (.snd u) V
  | pair {p q L t u s v M V} : Path p L t u M → Path q L s v V →
      Path (.pair p q) L (.pair t s) (.pair u v) (.prod M V)
  | slet {p q L t u s v K M} : Path p L t u K → Path q K s v M →
      Path (.slet p q) L (.slet t s) (.slet u v) M
  | fix {p q L t u s v K M} : Path p L t u K → Path q (.prod K M) s v M →
      Path (.fix p q) L (.fix t s) (.fix u v) M

/-- All structural, equivalence and congruence rules for label equations.
The predicate is used with `Outer`, which stops at region and typing premises. -/
def Congruence : Rule → Prop
  | .andBeta1 | .andBeta2 | .andEta | .topEta | .arrEta | .stoupBetaLab
    | .fixBeta | .fixNat | .fixDiag | .fixUnique | .fixSim => False
  | _ => True

/-- The fully exposed congruence structure stops at a lambda, stoup or top. -/
def spine : {Δ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} → RTm (model N) Δ l i → Spine
  | _, _, _, .fst t => .fst (spine t)
  | _, _, _, .snd t => .snd (spine t)
  | _, _, _, .pair t s => .pair (spine t) (spine s)
  | _, _, .lab _, .slet t s => .slet (spine t) (spine s)
  | _, _, _, .fix t s => .fix (spine t) (spine s)
  | _, _, _, _ => .leaf

end SSA.WitnessCuts
