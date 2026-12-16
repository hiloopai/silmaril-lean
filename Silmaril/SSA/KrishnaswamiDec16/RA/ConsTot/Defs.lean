module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ConsTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Conservativity with levels (notes/concurrent/ra/proofs.md (RA-C), the total mode)

(RA-C) for the least relations: `RSafeDTot` at a current view, for lifted postconditions, exactly if
`Machine.SafeDTot` with the erased part.  The two directions are the two inductions that the notes
sketch; each clause is the clause of `RA/Cons.lean`, and the conditions of the total mode pass as
they are: the levels and the locksets are the same, a part and its erasure have the same cells, and
an action at a view has an outcome exactly if the SC action from the erasure has
(`Over.step_erase`).

* `Over.upQT`, `Over.upST`: the lifts of postconditions that depend on the lockset.
* `Over.rSafeDTot_of_safeDTot`, `Over.safeDTot_of_rSafeDTot`, `Over.rSafeDTot_iff`,
  `Over.rSafeDTot_iff_monoD`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

/-- The lift of a postcondition at `ret` that depends on the lockset. -/
def upQT (Q : PostT 𝔸 W Fml X) : RPostQT 𝔸 Mem Fml X := fun O => R.upQ (Q O)

/-- The lift of a postcondition at `stop` that depends on the lockset. -/
def upST (Sp : PostP 𝔸 W Fml) : RPostST 𝔸 Mem Fml := fun O => R.upS (Sp O)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem upQT_empty :
    R.upQT (fun _ _ => (∅ : Set (X × Part 𝔸 W Fml))) = fun _ _ => ∅ :=
  funext fun _ => R.upQ_empty

omit [Nominal 𝔸 Fml] in
/-- The postcondition at `stop` of a child is the lift of the SC one. -/
theorem stopPostT_semUp (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qf : Fml) :
    stopPostT tot (R.semUp sem) Qf = R.upST (_root_.SSA.stopPost tot sem Qf) :=
  funext fun _ => funext fun _ => Set.ext fun _ =>
    ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end Over

end RAV

end SSA
