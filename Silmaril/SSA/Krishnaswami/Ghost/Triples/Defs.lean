module

public import Silmaril.SSA.Krishnaswami.Ghost.Machine.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Triples.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The ghost steps (lab-assertions-theory.md 5.2 (a), (b); 4.5 (b))

Side conditions, on a family `𝓟` of sets of states (theory 5.1 gives these readings):

* `Fam.Determinate`: no state has two splittings `w = w₁ · p₁ = w₂ · p₂` with `pᵢ ∈ 𝓟(aᵢ)` and
  `(a₁, w₁) ≠ (a₂, w₂)`;
* `Fam.Functional`: no state has two such splittings with `a₁ ≠ a₂`.

About the sets of outcomes:

* `inhaleSet_rep`: an outcome of an inhale from `h · g` with `h ∈ F` has a representative in
  `𝓟(a) ∗ F`, whose private names avoid `g` and the postcondition;
* `exhaleSet_eq`: under `Determinate`, from `w₀ · p` with `p ∈ 𝓟(e)` the only outcome is `ν∅. (e, w₀)`;
* `observeSet_eq`: under `Functional`, from `w = w₀ · p` it is `ν∅. (e, w)`;
* `newSet_rep`: the outcome of `new` has a representative whose name avoids a given finite set.

In the machine with ghost steps:

* `triple_inhale`, `triple_exhale`, `triple_observe`, `triple_new`: the triples of note 3.8,
  each with a frame; the last three are total;
* `det_exhale`, `det_observe`, `det_new`, `ro_observe`, `nb_exhale`, `nb_observe`, `nb_new`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- `determinate(y. P)`, read as theory 5.1 does. -/
def Fam.Determinate (𝓟 : Fam 𝔸 A W) : Prop :=
  ∀ ⦃w w₁ p₁ w₂ p₂ : W⦄ ⦃a₁ a₂ : A⦄, Join w₁ p₁ w → Join w₂ p₂ w → p₁ ∈ 𝓟.sat a₁ →
    p₂ ∈ 𝓟.sat a₂ → a₁ = a₂ ∧ w₁ = w₂

/-- `functional(y. P)`, read as theory 5.1 does. -/
def Fam.Functional (𝓟 : Fam 𝔸 A W) : Prop :=
  ∀ ⦃w w₁ p₁ w₂ p₂ : W⦄ ⦃a₁ a₂ : A⦄, Join w₁ p₁ w → Join w₂ p₂ w → p₁ ∈ 𝓟.sat a₁ →
    p₂ ∈ 𝓟.sat a₂ → a₁ = a₂

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Fam.Determinate.functional {𝓟 : Fam 𝔸 A W} (h : 𝓟.Determinate) : 𝓟.Functional :=
  fun _ _ _ _ _ _ _ h1 h2 h3 h4 => (h h1 h2 h3 h4).1

/-- The postcondition of `inhale(𝓟)` in the frame `F`. -/
def inhalePost (𝓟 : Fam 𝔸 A W) (F : Set W) : Set (A × W) := {q | q.2 ∈ star (𝓟.sat q.1) F}

end Sets

section Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

variable (S₀) in
/-- The tree `inhale(𝓟) ▹ ret`. -/
noncomputable def inhaleT (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : Tree (ghostSig 𝔸 S₀ El W).R (El s) :=
  Tree.op (R := (ghostSig 𝔸 S₀ El W).R) (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale s)) 𝓟)

variable (S₀) in
/-- The tree `exhale(𝓟) ▹ ret`. -/
noncomputable def exhaleT (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : Tree (ghostSig 𝔸 S₀ El W).R (El s) :=
  Tree.op (R := (ghostSig 𝔸 S₀ El W).R) (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟)

variable (S₀) in
/-- The tree `observe(𝓟) ▹ ret`. -/
noncomputable def observeT (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : Tree (ghostSig 𝔸 S₀ El W).R (El s) :=
  Tree.op (R := (ghostSig 𝔸 S₀ El W).R) (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.observe s)) 𝓟)

variable (𝔸 S₀ El W) in
/-- The tree `new ▹ ret`. -/
noncomputable def newT : Tree (ghostSig 𝔸 S₀ El W).R 𝔸 :=
  Tree.op (R := (ghostSig 𝔸 S₀ El W).R) (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr .new) PUnit.unit)

/-- The tree of an action of the given signature. -/
noncomputable def actT (a : S₀.Act) : Tree (ghostSig 𝔸 S₀ El W).R (S₀.R a) :=
  Tree.op (R := (ghostSig 𝔸 S₀ El W).R) (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg)

end Machine

end SSA
