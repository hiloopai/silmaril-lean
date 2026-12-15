module

public import Silmaril.SSA.Krishnaswami.Run.Op.Thms
public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Holds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Validity of a tree (lab-assertions-theory.md 6.1, without the syntax)

* `Fx`: what an effect means: which of `ro`, `det`, `nb` it satisfies.
* `Mode`: partial or total.
* `Holds m ε D₀ c P Q`: `c : P ⟶ Q` in the mode `m`, and `Ψ_π(P, c)` for each `π` that `ε` satisfies,
  with `D₀` for `Ψ_nb`.

The closure properties are the semantic content of the structural typing rules:
`Holds.ret`, `conseq`, `sub`, `union`, `frame`, `bind`, `dagger`, `daggerTotal`, `of_agree`, `roInv`.

Validity with an effect at each exit (theory 6.6):

* `Pred`, `Fx.has`: the predicates `ro`, `det`, `nb`, and `π(ε)`.  `Psi π D₀ c P`: `Ψ_π(P, c)`.
* `Fx.restr Q e π`: for a postcondition `Q` and an effect `e x` at each exit `x`, the part `Q^π` of `Q`
  at the exits whose effect satisfies `π`.
* `HoldsL m ε D₀ c P Q e`: `c : P ⟶ Q` in the mode `m`, and for each `π` that `ε` satisfies, `Ψ_π(P, c)`
  and `c : P ⟶ Q^π`.  The second triple is partial in both modes.  `holdsL_one_iff`: `Holds` is the
  case in which every exit has the effect `1`.
* Each clause is separate (6.6 (a)), so each law is the law of the triple at `Q^π` and of one `Ψ`:
  `HoldsL.ret`, `conseq`, `mono`, `sub`, `union`, `frame`, `monoD`, `of_agree`, `roInv`, `shrink`;
  `HoldsL.bind` and `Holds.bindL`, 6.6 (b); `HoldsL.dagger` and `HoldsL.daggerTotal`, 6.6 (c);
  `HoldsL.seq`, the rule `then`.

The effects of the exits are invariant under permutations: `e (σ • x) = e x`.  This is a
hypothesis of the laws that need a support of `Q^π`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

/-- The meaning of an effect: the predicates it satisfies. -/
structure Fx where
  ro : Prop
  det : Prop
  nb : Prop

namespace Fx

/-- `ε ≤ ε'`: every predicate of `ε'` holds of `ε`. -/
def le (ε ε' : Fx) : Prop := (ε'.ro → ε.ro) ∧ (ε'.det → ε.det) ∧ (ε'.nb → ε.nb)

/-- The meaning of `1`. -/
def one : Fx := ⟨True, True, True⟩

/-- The meaning of `⟨inhale⟩`: none of the predicates. -/
def none : Fx := ⟨False, False, False⟩

/-- The meaning of `⟨exhale⟩` and of `⟨new⟩`. -/
def detNb : Fx := ⟨False, True, True⟩

/-- The meaning of `ε · ε'` and of `ε ∨ ε'`. -/
def both (ε ε' : Fx) : Fx := ⟨ε.ro ∧ ε'.ro, ε.det ∧ ε'.det, ε.nb ∧ ε'.nb⟩

end Fx

/-- The predicates on effects that have a meaning (theory 4.1). -/
inductive Pred
  | ro
  | det
  | nb

namespace Fx

/-- `π(ε)` -/
def has (ε : Fx) : Pred → Prop
  | .ro => ε.ro
  | .det => ε.det
  | .nb => ε.nb

theorem le_iff {ε ε' : Fx} : ε.le ε' ↔ ∀ π, ε'.has π → ε.has π :=
  ⟨fun h π => by cases π <;> [exact h.1; exact h.2.1; exact h.2.2],
    fun h => ⟨h .ro, h .det, h .nb⟩⟩

theorem le.has {ε ε' : Fx} (h : ε.le ε') {π : Pred} (hπ : ε'.has π) : ε.has π :=
  le_iff.1 h π hπ

theorem le_refl (ε : Fx) : ε.le ε := ⟨id, id, id⟩

theorem le.trans {ε ε' ε'' : Fx} (h : ε.le ε') (h' : ε'.le ε'') : ε.le ε'' :=
  ⟨fun e => h.1 (h'.1 e), fun e => h.2.1 (h'.2.1 e), fun e => h.2.2 (h'.2.2 e)⟩

theorem has_one (π : Pred) : Fx.one.has π := by cases π <;> trivial

theorem not_has_none (π : Pred) : ¬ Fx.none.has π := by cases π <;> exact id

theorem has_both {ε ε' : Fx} {π : Pred} : (ε.both ε').has π ↔ ε.has π ∧ ε'.has π := by
  cases π <;> exact Iff.rfl

/-- `1` has every predicate. -/
theorem one_le (ε : Fx) : Fx.one.le ε := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

/-- An effect with no predicate is above every effect. -/
theorem le_none (ε : Fx) : ε.le Fx.none := ⟨False.elim, False.elim, False.elim⟩

theorem both_le_left (ε ε' : Fx) : ε.le (ε.both ε') := ⟨fun h => h.1, fun h => h.1, fun h => h.1⟩

theorem both_le_right (ε ε' : Fx) : ε'.le (ε.both ε') :=
  ⟨fun h => h.2, fun h => h.2, fun h => h.2⟩

/-- `Q^π`: the part of a postcondition at the exits whose effect has the predicate `π`. -/
def restr {X W : Type*} (Q : Set (X × W)) (e : X → Fx) (π : Pred) : Set (X × W) :=
  {q | q ∈ Q ∧ (e q.1).has π}

section Restr

variable {X Y W : Type*} {π : Pred}

theorem restr_one (Q : Set (X × W)) : restr Q (fun _ => Fx.one) π = Q := by
  ext q
  exact ⟨fun h => h.1, fun h => ⟨h, has_one π⟩⟩

theorem restr_mono {Q Q' : Set (X × W)} {e e' : X → Fx} (hQ : Q ⊆ Q')
    (he : ∀ x, (e x).has π → (e' x).has π) : restr Q e π ⊆ restr Q' e' π :=
  fun q hq => ⟨hQ hq.1, he q.1 hq.2⟩

theorem restr_sumPost (Q : Set (Y × W)) (I : Set (X × W)) (e : Y → Fx) (eI : X → Fx) :
    restr (sumPost Q I) (Sum.elim e eI) π = sumPost (restr Q e π) (restr I eI π) := by
  ext ⟨z, w⟩
  cases z <;> exact Iff.rfl

end Restr

end Fx

/-- The mode of a judgement. -/
inductive Mode
  | part
  | tot

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `c : P ⟶ Q` in a mode. -/
def TripleM : Mode → Tree S.R X → Set W → Set (X × W) → Prop
  | .part => M.Triple
  | .tot => M.TripleTotal

/-- Validity of a tree at a precondition, a postcondition and an effect. -/
def Holds (m : Mode) (ε : Fx) (D₀ : Finset 𝔸) (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) :
    Prop :=
  M.TripleM m c P Q ∧ (ε.ro → M.Ro c P) ∧ (ε.det → M.Det c P) ∧ (ε.nb → M.Nb D₀ c P)

/-- `Ψ_π(P, c)`, with the set `D₀` for `Ψ_nb`. -/
def Psi (π : Pred) (D₀ : Finset 𝔸) (c : Tree S.R X) (P : Set W) : Prop :=
  match π with
  | .ro => M.Ro c P
  | .det => M.Det c P
  | .nb => M.Nb D₀ c P

/-- Validity of a tree whose exits have effects (theory 6.6): `c : P ⟶ Q` in the mode `m`, and
for each `π` that `ε` satisfies, `Ψ_π(P, c)` and `c : P ⟶ Q^π`, where `Q^π` is `Q` at the exits `x`
with `π(e x)`. -/
def HoldsL (m : Mode) (ε : Fx) (D₀ : Finset 𝔸) (c : Tree S.R X) (P : Set W) (Q : Set (X × W))
    (e : X → Fx) : Prop :=
  M.TripleM m c P Q ∧ ∀ π, ε.has π → M.Psi π D₀ c P ∧ M.Triple c P (Fx.restr Q e π)

end Machine

end SSA
