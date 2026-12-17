module

public import Silmaril.SSA.LoopConversion.Divergence.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Defs

/-!
# Private heap conversions in the SC loop square

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ghost.md`, case (c)
at `40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`.
These tests and the recording proof are independent extensions.
-/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- Exclude autonomous divergence of the base computation on admitted heaps.
Partial validity and privacy separately exclude faults and thread formers. -/
def Terminates (J : LTyR (thr A).parts Γ m) (h : CTm (thr A) Γ ξ m' (.lab m)) : Prop :=
  ∀ γ x w, Owned J γ x w → ¬ (model A).Mt.Diverges (base h γ x) w

/-- Old names are still in the environment, converted parameter or updated
part (including its tokens). Test actual returning outcomes of the conversion. -/
def Retains (J : LTyR (thr A).parts Γ m) (h : CTm (thr A) Γ ξ m' (.lab m)) : Prop :=
  ∀ γ x, ∀ p ∈ J.at γ x, ∀ y v, (model A).Mt.Exits (base h γ x) p.1.1 ∅ y v →
    supp (𝔸 := A) x ∪ supp p.1.1 ⊆ supp γ ∪ supp y ∪ supp (v, p.1.2)

/-- Restrict a label invariant to inputs supported in a fixed reservation. -/
def within (D : Finset A) (J : LTyR (thr A).parts Γ m) (γ : (model A).env Γ) (o : Obs) :
    Set ((model A).lab m × Part A (Heap A) (thr A).Fml) :=
  {z | z ∈ postD J γ o ∧ supp z ⊆ D}

/-- One original round may interact and introduce names. On a backedge
the parameter and part have to fit in the *entry* reservation again.
There is no name condition on a left exit. -/
def FeedbackWithin (J : LTyR (thr A).parts Γ m) (t : CTm (thr A) Γ ξ (.prod k m) (.lab m)) : Prop :=
  ∀ γ o D x p, supp γ ⊆ D → (x, p) ∈ within D J γ o →
    (model A).Mt.SafeDRev (thr A).sem (fun _ => sumPost Set.univ (within D J γ o))
      (fun _ => ∅) D (t.den γ x) p

end SSA.LoopConversion.SilentTransfer
