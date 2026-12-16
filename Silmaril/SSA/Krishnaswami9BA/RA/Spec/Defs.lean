module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Spec.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The specifications of the actions, in the RA machine (notes/concurrent/ra/proofs.md (RA-H))

An action with a specification `{Pre} f(a) {x. Post}` in the SC machine has it in an RA machine over
it, at a view that is current for the part: if `Cur V p` and `erase p ∈ ⟦Pre⟧` then from every `p · g`
the action at `V` does not fault, and each outcome is `νB. ((x, V'), p' · g)` with `V ≤ V'`, `Cur V' p'`
and `erase p' ∈ ⟦Post⟧ x`.

* `Machine.SpecAt M k a n Pre Post fr`: the action `⟨k, a⟩` of the SC machine has the specification
  `{Pre} {x. Post x}`, where `n` are the names of the specification.  It is the body of
  `Ref.Spec.Valid` at one argument and one ghost: (I0) and (I2), and with `fr` the names of the
  result are private.
* `Over.RSpecAt R k a n Pre Post fr`: the same in the RA machine, in the same shape.  The part is
  an RA memory `p` with a view `V` that is current for it, and the precondition is asked of
  `erase p`; an outcome has a representative `νB. ((x, V'), p' · g)` with `V ≤ V'`, `Cur V' p'` and
  `erase p' ∈ Post x`.
* `Over.spec_step`: **(RA-H)**, for every step.  From `SpecAt`, for a postcondition that the
  permutations that fix `n` keep: the action at `V` does not fault from `p · g`, and every step
  whose new names avoid `n` is to `p' · g` with what is said above.  By `act_safe`, `act_cur`,
  `act_erase`.
* `Over.spec_ra`: **(RA-H)**: `SpecAt` gives `RSpecAt`.
* `Ref.Spec.RValid R sp fr`, for an RA machine over the machine of threads of a model, and
  `Ref.Spec.RValid₀ R₀ sp fr`, over the machine of the model: the specification `sp` in the RA
  machine.  `Ref.Spec.Valid.rValid`, `Ref.Spec.Valid.rValid₀`: a valid specification is RA-valid.
* `RAV.specs_rValid`, `RAV.specs_rValid₀`: the five specifications of the standard model
  (`read`, `write`, `alloc`, `free`, and `flip`) at `overT 𝔸` and at `over 𝔸`.
* `spec_read_view`, `spec_write_view`, `spec_alloc_view`, `spec_free_view`: the view after, as in
  the table of (RA-H): `V`, `V[l ↦ t]`, `V[x ↦ t]`, `V`.  For `read` this is at a current view.
* `Over.machT_observe_step`: the ghost step `observe` has no specification of this kind (it is
  not an action of the model).  What it has in the SC machine (`Ref.observe_step`) it has at a
  view: for a functional family and a part whose erasure is in it, the one outcome
  `ν∅. ((e, V), m)`.  No currency is asked.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- The action `⟨k, a⟩` has the specification `{Pre} {x. Post x}`, whose names are `n`: from a
state with a part in `Pre` its step is a non-empty set of outcomes, each `νB. (x, h' · g)` with
`h' ∈ Post x`, in every frame.  With `fr`, the names of the result are private.  This is the
body of `Ref.Spec.Valid`. -/
def SpecAt (M : Machine 𝔸 S W) (k : S.Kind) (a : S.Arg k) (n : Finset 𝔸) (Pre : Set W)
    (Post : S.Ret k → Set W) (fr : Prop) : Prop :=
  ∀ h ∈ Pre, ∀ g w, Join h g w → ∃ O, M.step ⟨k, a⟩ w = some O ∧ O ≠ ∅ ∧
    ∀ o ∈ O, ∃ (B : Finset 𝔸) (x : S.Ret k) (h' w' : W), o = Res.mk B (x, w') ∧
      Disjoint B (n ∪ supp h ∪ supp g) ∧ Join h' g w' ∧ h' ∈ Post x ∧
      supp (x, h') ⊆ n ∪ supp h ∪ B ∧ (fr → supp x ⊆ B)

end Machine

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

/-- The action `⟨k, a⟩` has the specification `{Pre} {x. Post x}` in the RA machine: at a view `V`
that is current for a part `p` whose erasure is in `Pre`, from every `p · g` its step is a non-empty
set of outcomes, each `νB. ((x, V'), p' · g)` with `V ≤ V'`, `V'` current for `p'`, and
`erase p' ∈ Post x`. -/
def RSpecAt (k : S.Kind) (a : S.Arg k) (n : Finset 𝔸) (Pre : Set W) (Post : S.Ret k → Set W)
    (fr : Prop) : Prop :=
  ∀ (V : RA.View 𝔸) (p : Mem), R.Cur V p → R.erase p ∈ Pre → ∀ g m, Join p g m →
    ∃ O, R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = some O ∧ O ≠ ∅ ∧
      ∀ o ∈ O, ∃ (B : Finset 𝔸) (x : S.Ret k) (V' : RA.View 𝔸) (p' m' : Mem),
        o = Res.mk B ((x, V'), m') ∧ Disjoint B (n ∪ supp V ∪ supp p ∪ supp g) ∧ Join p' g m' ∧
        V ≤ V' ∧ R.Cur V' p' ∧ R.erase p' ∈ Post x ∧
        supp (𝔸 := 𝔸) (((x, V'), p') : (S.Ret k × RA.View 𝔸) × Mem) ⊆ n ∪ supp V ∪ supp p ∪ B ∧
        (fr → supp x ⊆ B)

end Over

end RAV

/-! ## The specifications of a model -/

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {f : S.EOp}

namespace SpecD16

/-- The specification `sp` in an RA machine over the machine of threads of the model: (RA-H). -/
def RValid (R : RAV.Over I.Mt Mem) (sp : SpecD16 I f) (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G),
    R.RSpecAt (.inl f) a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr

/-- The specification `sp` in an RA machine over the machine of the model. -/
def RValid₀ (R : RAV.Over I.mach Mem) (sp : SpecD16 I f) (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G),
    R.RSpecAt f a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr

end SpecD16

end Ref

end SSA
