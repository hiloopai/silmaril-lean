module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqTrans.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqFrame.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type is an equality of thread trees at a part
(notes/concurrent/model.md 5.1, 5.9; (D8) to (D10), (G5))

* `TEqMono T Q Sp D c c' p`: `c ≈_T c'` at the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at
  `stop` (`Machine.TEq` of `Thread/TEq.lean`, at the machine of threads of the model), for
  postconditions that are monotone in the names known.
* The fields of `EqSem` for `TEqMono`, each from the theorem of `≈_T` named:
  `TEqMono.safe`, `TEqMono.refl` (`TEq.refl`), `TEqMono.symm` (`TEq.symm`), `TEqMono.trans`
  (`TEq.trans`), `TEqMono.bind` (`TEq.bind`), `TEqMono.fork` (`TEq.thr'`), `TEqMono.frame`
  (`TEq.frame`), `TEqMono.forget` (`TEq.forget_names`), `TEqMono.dagger` (`TEq.dagger` of
  `Thread/TEqIter.lean`).
* `EqSem.ofTEq T hE hI hW1 hLP`: the instance.
* `ceqReg_ofTEq_iff`: an equation holds of the instance if and only if the denotations of its two
  sides are equal at the type, at each part of the precondition.

## What the instance takes

* `hLP : ∀ p, LocksPrecise T.sem p`: the formula of every cell of a lock is precise
  (`locksPrecise_of_precise`: so it is if every formula is).  Reflexivity, transitivity, the frame
  law and the law of names use it, at `release`, whose clause in safety does not ask that the
  formula of the lock is precise (`Thread/TEqRefl.lean`).
* The postconditions are monotone in the names known.  The fields `refl`, `bind`, `dagger`, `fork`
  and `frame` of `EqSem` say so; `trans` does not, and the proof of transitivity of `≈_T` uses it
  (`Thread/TEqTrans.lean`).  So the relation of the instance is `≈_T` at monotone postconditions:
  the postconditions that the judgement of equations uses are such (`monotone_namesPost`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Equality at a type, at postconditions that are monotone in the names known. -/
def TEqMono (T : ThrModel I) {X : Type} [Nominal 𝔸 X] (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  Monotone Q ∧ Monotone Sp ∧ I.Mt.TEq T.sem Q Sp D c c' p

variable {T : ThrModel I}

/-- The locks of every part have precise formulas, if every formula is precise. -/
theorem locksPrecise_of_precise (h : ∀ φ : T.Fml, Precise T.sem φ) (p : Part 𝔸 W T.Fml) :
    LocksPrecise T.sem p := fun _ cz _ => h cz.fml

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

theorem TEqMono.safe (h : TEqMono T Q Sp D c c' p) : I.Mt.SafeD T.sem Q Sp D c p :=
  h.2.2.unfold.safe

/-- (D8) -/
theorem TEqMono.symm (h : TEqMono T Q Sp D c c' p) : TEqMono T Q Sp D c' c p :=
  ⟨h.1, h.2.1, h.2.2.symm⟩

variable (hEt : I.Mt.Equivariant) (hIt : I.Mt.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

include hIt hW1 hLP in
/-- (D8), `TEq.refl` -/
theorem TEqMono.refl (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D)
    (h : I.Mt.SafeD T.sem Q Sp D c p) : TEqMono T Q Sp D c c p :=
  ⟨hQ, hSp, Machine.TEq.refl hIt hW1 (fun _ p _ => hLP p) hQ hSp hp (hLP p) h⟩

include hEt hIt hW1 hLP in
/-- (D8), `TEq.trans` -/
theorem TEqMono.trans (h : TEqMono T Q Sp D c c' p) (h' : TEqMono T Q Sp D c' c'' p) :
    TEqMono T Q Sp D c c'' p :=
  ⟨h.1, h.2.1, Machine.TEq.trans hEt hIt hW1 T.sem_smul (fun _ p _ => hLP p) h.1 h.2.1 (hLP p)
    h.2.2 h'.2.2⟩

include hEt hIt hW1 in
/-- (D9), sequencing: `TEq.bind`. -/
theorem TEqMono.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : TEqMono T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      TEqMono T Q' Sp D' (d x) (d' x) p') :
    TEqMono T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  ⟨hQ', hSp, Machine.TEq.bind hEt hIt hW1 hc.1 hQ' hSp hd hd' hsd
    (hc.2.2.weaken subset_rfl (fun _ _ h => hc.1 h) fun _ _ _ _ h => h.elim)
    fun D' x p' h1 h2 _ h3 => (hk D' x p' h1 h2 h3).2.2⟩

end Fields

end Ref

end SSA
