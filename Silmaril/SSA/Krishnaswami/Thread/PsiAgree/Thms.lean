module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiAgree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The predicates on segments and agreement along frames (notes/concurrent/theorems.md (T4) (b))

For two trees of the model, with no thread node, that agree along frames (`AgreeNom` of
`Par/AlongNom.lean`) from the part in every frame: the first has each of the three predicates on
segments when the second has it.  Agreement says nothing of faults, so the first tree is asked not
to fault.

Agreement has four clauses: the two trees have the same ends, come to the same states of the
environment, diverge at the same states, and have the same infinite runs.  `Ψ_nb` reads the second
and the third, each by itself: "for every state that some run reaches, some run exits there or
diverges there".  So it is kept, and it does not look at the results: it is kept also by
agreement with related ends (`RelNom` of `Par/RelNom.lean`), which is what the first segments of
two threads equal at a type have.

* `DivD.along_triv`: a run in one frame that diverges is a run beside the environment that does
  nothing.  The converse is `ADiv.diverges_triv` of `Par/AlongCov.lean`.
* `AgreeNom.exitsTo`, `AgreeNom.diverges`: trees that agree have the same outcomes in one frame.
* `psiRo_of_agreeNom`: `Ψ_ro` is kept.  Agreement is transitive.
* `AgreeNom.oneOut`, `psiDet_of_agreeNom`: `Ψ_det` is kept.  The outcomes in one frame are the same.
* `NbAt.of_cover`: a tree whose runs come only to states that the runs of another come to, and
  that ends where the other ends, is not blocked if the other is not.
* `RefNom.aEnds`, `NbAt.of_agreeNom`, `psiNb_of_agreeNom`: `Ψ_nb` is kept.
* `RelHalf.aEnds`, `NbAt.of_relNom`, `psiNb_of_relNom`: `Ψ_nb` is kept by agreement with related
  ends, whatever the relation, for trees with results of two types.
* `ARuns.of_bot`, `NbAt.bot`, `psiNb_of_psiRo`: `⊥` is not blocked, and `Ψ_ro` implies `Ψ_nb`: a
  tree that agrees with `⊥` or with a `ret` is not blocked, since they are not.

## (T4) (b), as far as it goes here

(T4) (b) says that a thread equal at a type to a `π`-safe thread is `π`-safe.  What is here is its
content for one segment.  For trees with no thread node: `psiRo_of_agreeNom` and
`psiNb_of_agreeNom`, and `psiDet_of_agreeNom` in one frame.  For the first segments of two thread
trees, whose ends are related and need not be the same: `psiNb_of_relNom`.  `Ψ_ro` of a first
segment is "agrees with `⊥` or with one `ret`", and the `ret` of a first segment that ends at a
thread node has the node in its result, so it is kept by `RelNom` only up to the relation on ends,
as `Ψ_det` is; that statement, and (b) for a whole thread tree (`PiSafe` from `TEq`), are not
here.

## A tree that can step to `⊥` need not agree with `⊥`

Let the machine have three actions that keep the frame.  `choice` never faults, leaves the state,
and has two results.  `drop` gives up a part `r` of the state: from `r · g` it goes to `g`.  `halt`
never faults and has no outcome.  Let

```
c   =  choice ▹ [ ⊥ ,  drop ; halt ]          c'  =  ⊥
```

Neither has an exit, beside any environment, and both diverge at the state at which they start:
`c` chooses `⊥`.  They do not agree from `r`.  Let the environment have two states, `q` with the
frame `emp` and `q'` with a frame that fits `emp` and does not fit `r`, and the one move from `q`
to `q'`.  A run of `c` comes to `q'`: it chooses the second branch, drops `r`, and then the
environment moves.  No run of `⊥` comes to `q'`: its part is `r` for ever, and the move is to a
frame that `r` does not fit.  So `c` covers `q'` and `⊥` does not, and the clause `covers` fails.
And `c` is blocked from `r`, at `q'`: every run that is at `q'` has dropped `r`, so its tree is
`halt`, which neither exits nor diverges.  `⊥` is not blocked (`NbAt.bot`).

With one truth value for "diverges or is at a marked state" in place of the clauses `covers` and
`divAt`, these two trees agreed, and `Ψ_nb` was not kept.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z']

/-! ## One frame -/

/-- A run in one frame that diverges, with its names apart, is a run beside the environment that
does nothing. -/
theorem DivD.along_triv {D : Finset 𝔸} {c : Tree S.R Z} {w : W} (hd : M.DivD D c w) :
    M.ADiv (Env.triv 𝔸 W) D c w PUnit.unit :=
  DivD.proof_along_triv hd

/-- Trees that agree have the same outcomes of the runs that exit, in one frame. -/
theorem AgreeNom.exitsTo (hE : M.Equivariant) {s : Finset 𝔸} {c c' : Tree S.R Z} {w : W}
    (hag : M.AgreeNom s c c' w) {o : Res 𝔸 (Z × W)} (ho : M.ExitsTo c w o) : M.ExitsTo c' w o :=
  AgreeNom.proof_exitsTo hE hag ho

/-- Trees that agree diverge together, in one frame.  Beside the environment that does nothing,
a run that comes to a configuration and diverges there is a run in one frame that diverges. -/
theorem AgreeNom.diverges (hE : M.Equivariant) (hI : M.NoInvent) {s : Finset 𝔸}
    {c c' : Tree S.R Z} {w : W} (hc : Supports (↑s : Set 𝔸) c) (hag : M.AgreeNom s c c' w)
    (hd : M.Diverges c w) : M.Diverges c' w :=
  AgreeNom.proof_diverges hE hI hc hag hd

/-! ## `Ψ_ro` -/

/-- `Ψ_ro` is kept by agreement: a tree that does not fault, and agrees from the part in every
frame with a tree that has `Ψ_ro`, has `Ψ_ro`. -/
theorem psiRo_of_agreeNom {D : Finset 𝔸} {c c' : Tree S.R Z} {h : W}
    (hag : ∀ g w, Join h g w → M.AgreeNom (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : M.psiRo Z D c' h) : M.psiRo Z D c h :=
  proof_psiRo_of_agreeNom hag hnf hΨ

/-! ## `Ψ_det` -/

/-- A tree that does not fault, and agrees with a tree that has one outcome, has one outcome. -/
theorem AgreeNom.oneOut (hE : M.Equivariant) (hI : M.NoInvent) {s : Finset 𝔸}
    {c c' : Tree S.R Z} {w : W} (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c')
    (hag : M.AgreeNom s c c' w) (hnf : ¬ M.Faults c w) (h : M.OneOut c' w) : M.OneOut c w :=
  AgreeNom.proof_oneOut hE hI hc hc' hag hnf h

/-- `Ψ_det` is kept by agreement: a tree that does not fault, and agrees from the part in every
frame with a tree that has `Ψ_det`, has `Ψ_det`. -/
theorem psiDet_of_agreeNom (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {c c' : Tree S.R Z} {h : W} (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (hag : ∀ g w, Join h g w → M.AgreeNom (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : psiDet M Z D c' h) : psiDet M Z D c h :=
  proof_psiDet_of_agreeNom hE hI hc hc' hag hnf hΨ

/-! ## `Ψ_nb` -/

/-- If the runs of `c` go with the environment only to states to which runs of `c'` go, and `c`
ends where `c'` ends, then `c` is not blocked if `c'` is not.  The two trees may have results of
two types. -/
theorem NbAt.of_cover {D : Finset 𝔸} {c : Tree S.R Z} {c' : Tree S.R Z'} {w : W}
    (hreach : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q q' : E.Q),
      D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
      ∀ (B N : Finset 𝔸) (c₁ : Tree S.R Z) (h' : W), M.ARuns E D₁ c w q B N c₁ h' q' →
        ∃ B' N' c₁' h'', M.ARuns E D₁ c' w q B' N' c₁' h'' q')
    (hends : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q q' : E.Q),
      D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
      M.AEnds E D₁ c' w q q' → M.AEnds E D₁ c w q q')
    (hnb : M.NbAt D c' w) : M.NbAt D c w :=
  NbAt.proof_of_cover hreach hends hnb

/-- A refinement ends where the tree it refines ends: by the clauses `exits` and `divAt`. -/
theorem RefNom.aEnds {s D₁ : Finset 𝔸} {c c' : Tree S.R Z} {w : W} (href : M.RefNom s c c' w)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (q q' : E.Q) (hs : s ⊆ D₁) (hN : E.Named D₁)
    (hq : Supports (↑D₁ : Set 𝔸) q) (hf : E.Fits w q) (he : M.AEnds E D₁ c w q q') :
    M.AEnds E D₁ c' w q q' :=
  RefNom.proof_aEnds href E q q' hs hN hq hf he

/-- A tree that is not blocked, and agrees with another, the other is not blocked: by the
clauses `covers`, `exits` and `divAt`. -/
theorem NbAt.of_agreeNom {D : Finset 𝔸} {c c' : Tree S.R Z} {w : W}
    (hag : M.AgreeNom (D ∪ supp w) c c' w) (hnb : M.NbAt D c' w) : M.NbAt D c w :=
  NbAt.proof_of_agreeNom hag hnb

/-- `Ψ_nb` is kept by agreement: a tree that does not fault, and agrees from the part in every
frame with a tree that has `Ψ_nb`, has `Ψ_nb`. -/
theorem psiNb_of_agreeNom {D : Finset 𝔸} {c c' : Tree S.R Z} {h : W}
    (hag : ∀ g w, Join h g w → M.AgreeNom (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : psiNb M Z D c' h) : psiNb M Z D c h :=
  fun g w hj => ⟨hnf g w hj, NbAt.of_agreeNom (hag g w hj) (hΨ g w hj).2⟩

/-! ## `Ψ_nb`, and related ends -/

/-- One half of an agreement with related ends: the second tree ends where the first ends,
whatever the relation on results. -/
theorem RelHalf.aEnds {ρ : Finset 𝔸 → Z → Z' → W → Prop} {s D₁ : Finset 𝔸} {c : Tree S.R Z}
    {c' : Tree S.R Z'} {w : W} (hr : M.RelHalf ρ s c c' w) (E : Env 𝔸 W)
    [MulAction (FinPerm 𝔸) E.Q] (q q' : E.Q) (hs : s ⊆ D₁) (hN : E.Named D₁)
    (hq : Supports (↑D₁ : Set 𝔸) q) (hf : E.Fits w q) (he : M.AEnds E D₁ c w q q') :
    M.AEnds E D₁ c' w q q' :=
  RelHalf.proof_aEnds hr E q q' hs hN hq hf he

/-- A tree that is not blocked, and agrees with another up to a relation on the results, the
other is not blocked. -/
theorem NbAt.of_relNom {ρ : Finset 𝔸 → Z → Z' → W → Prop} {D : Finset 𝔸} {c : Tree S.R Z}
    {c' : Tree S.R Z'} {w : W} (hr : M.RelNom ρ (D ∪ supp w) c c' w) (hnb : M.NbAt D c' w) :
    M.NbAt D c w :=
  NbAt.proof_of_relNom hr hnb

/-- `Ψ_nb` is kept by agreement with related ends, whatever the relation: a tree that does not
fault, and agrees up to a relation on the results, from the part in every frame, with a tree that
has `Ψ_nb`, has `Ψ_nb`.  This is the form for the first segments of two thread trees. -/
theorem psiNb_of_relNom {ρ : W → Finset 𝔸 → Z → Z' → W → Prop} {D : Finset 𝔸} {c : Tree S.R Z}
    {c' : Tree S.R Z'} {h : W}
    (hr : ∀ g w, Join h g w → M.RelNom (ρ w) (D ∪ supp w) c c' w)
    (hnf : ∀ g w, Join h g w → ¬ M.Faults c w) (hΨ : psiNb M Z' D c' h) : psiNb M Z D c h :=
  fun g w hj => ⟨hnf g w hj, NbAt.of_relNom (hr g w hj) (hΨ g w hj).2⟩

/-! ## `Ψ_ro` implies `Ψ_nb` -/

/-- A run of `⊥` is moves of the environment. -/
theorem ARuns.of_bot {E : Env 𝔸 W} {D : Finset 𝔸} {c' : Tree S.R Z} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D (⊥ : Tree S.R Z) h q B N c' h' q') : c' = ⊥ :=
  ARuns.proof_of_bot r

/-- `⊥` is not blocked: at each state it comes to, it diverges. -/
theorem NbAt.bot (D : Finset 𝔸) (w : W) : M.NbAt D (⊥ : Tree S.R Z) w :=
  NbAt.proof_bot D w

/-- `Ψ_ro` implies `Ψ_nb`: a tree that agrees with `⊥` or with a `ret` is not blocked. -/
theorem psiNb_of_psiRo {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : M.psiRo Z D c h) :
    psiNb M Z D c h :=
  proof_psiNb_of_psiRo hΨ

end Machine

end SSA
