module

public import Silmaril.SSA.NativeRATotal.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Defs
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
import Silmaril.Proofs.SSA.NativeRATotal.Region
import Silmaril.Proofs.SSA.NativeRATotal.Transfer

/-!
# Native RA total correctness from either SC lower closure

Independent proofs for Neel Krishnaswami's *ssa-v2*, non-atomic RA.
See `docs/ssa/ssa-v2/comparisons/native-ra-total.md` for the contract and clients.
-/

public section
namespace SSA.NativeRATotal
section Scheduling

open Pool SC.Pool Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W F X Mem : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable (R : Over M Mem) (he : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))
  {c : Tree (thrSigF A F S).R X} {D : Finset A} {Post : PostT A W F X}
  {w g : W} {m : Mem} {V : RA.View A} {C : WithTop ℕ} {O : Finset ℕ}

include he in
/-- Every view excludes divergence, even when an access could fault.
No nonblocking or exit-lockset test enters this implication. -/
theorem not_diverges (ht : TotCl M sem lvl Post (fun _ _ => ∅) D c (w, emp) C O)
    (join : Join w g (R.erase m)) :
    ¬ RPoolDiverges R.MR (St.init c.forget, Views.init V) m :=
  (Proofs.progress R he ht join).1

include he in
/-- A closed obligation and I0 also exclude every reachable deadlock.
The physical view need not be current for this implication alone. -/
theorem not_deadlocks (nb : ∀ a w, M.step a w ≠ some ∅)
    (ht : TotCl M sem lvl Post (fun _ _ => ∅) D c (w, emp) ⊤ ∅)
    (finish : ∀ O U y, y ∈ Post O U → O = ∅) (join : Join w g (R.erase m)) :
    ¬ RPoolDeadlocks9BA R.MR (St.init c.forget, Views.init V) m :=
  (Proofs.progress R he ht join).2 rfl rfl finish nb

variable {Pre : Set W} {Q : Set (X × Part A W F)}

include he in
/-- The reservation and hereditary post may vary with the owned SC world.
The fixed target post needs no finite support. Currency on the owned part
comes from `upPre` and the original RA frame is preserved. -/
theorem total (nb : ∀ a w, M.step a w ≠ some ∅)
    (h : ∀ w ∈ Pre, ∃ D Post, TotCl M sem lvl Post (fun _ _ => ∅) D c (w, emp) ⊤ ∅ ∧
      ∀ O U y, y ∈ Post O U → y ∈ Q ∧ O = ∅) :
    RPoolTripleTotalV R.MR (St.init (Tree.forget c)) (R.upPre Pre)
      (plusR (R.upQ (fun _ => Q) ∅)) :=
  Proofs.total R he nb h

variable {d : Tree (thrSigF A F S).R X}

/-- Every possible divergence of the lower program is possible for the
upper program at the very same RA start. No I0 premise is needed. -/
theorem diverges_mono (le : LeRet M sem D c d (w, emp)) (cur : R.CurAt V w m) :
    RPoolDiverges R.MR (St.init c.forget, Views.init V) m →
    RPoolDiverges R.MR (St.init d.forget, Views.init V) m :=
  (Proofs.progress_le R le cur).1

/-- Under I0 the same direction holds for possible native deadlock. -/
theorem deadlocks_mono (nb : ∀ a w, M.step a w ≠ some ∅)
    (le : LeRet M sem D c d (w, emp)) (cur : R.CurAt V w m) :
    RPoolDeadlocks9BA R.MR (St.init c.forget, Views.init V) m →
    RPoolDeadlocks9BA R.MR (St.init d.forget, Views.init V) m :=
  (Proofs.progress_le R le cur).2 nb

/-- A native total triple with a lifted SC post descends along SC order
when the upper program is SC run-valid for that post. Order and validity
are needed only at one reservation per admitted SC world. -/
theorem total_of_le (nb : ∀ a w, M.step a w ≠ some ∅)
    (h : ∀ w ∈ Pre, ∃ D, LeRet M sem D c d (w, emp) ∧
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D d (w, emp))
    (upper : RPoolTripleTotalV R.MR (St.init d.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅))) :
    RPoolTripleTotalV R.MR (St.init c.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅)) :=
  Proofs.total_of_le R nb h upper

end Scheduling

section Exit

open Nom SepAlg RAV
variable {A W X Mem : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [NomSepAlg A W] [NomSepAlg A Mem] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] {M : Machine A S W}
  (R : Over M Mem) {σ : St A S X} {V : RA.View A} {m p g : Mem}
  {Pre : Set (RA.View A × Mem)} {Post : Set (X × RA.View A × Mem)}

/-- Every admitted framed start of a native total triple has an actual
returning schedule. This holds even for a pool with existing children. -/
theorem exists_exit (ht : RPoolTripleTotalV R.MR σ Pre Post)
    (input : (V, p) ∈ Pre) (hj : Join p g m) :
    ∃ B x V' n, RPoolExitsV R.MR (σ, Views.init V) m B x V' n :=
  Proofs.exists_exit R ht input hj

end Exit

section Region

open Designated Designated.Ref Designated.SC Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : Over I.Mt Mem) {T : ThrModel I.toInterpretation N}

variable {l : S.LTy} {Post : PostL T l} {D : Finset A} {c : T.Tr (I.lab l)}
  {P : Set (LPart A W T.Fml)}

variable {Pre : Set W} {Q : Set (I.lab l × Part A W T.Fml)} {o : Obs}

/-- Run a region or a label at a supplied environment as the main thread.
Its post must clear the lockset and imply the requested SC return post. -/
theorem total_at (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (valid : (raTotCl R T).ValidAt Post D c P) (allows : o.Allows ⊤ ∅)
    (entry : ∀ w ∈ Pre, ((w, emp), o) ∈ P)
    (finish : ∀ O y, y ∈ postPT Post o ∅ O → y ∈ Q ∧ O = ∅) :
    RPoolTripleTotalV R.MR (St.init c.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅)) :=
  Proofs.total_at R nb valid allows entry finish

variable {Y : S.Ty} {φ : Fx} {G : CAssn T []} {F : CAssn T [Y]}
  {r : CTm T [] .nil (.arr Y) .reg}

/-- Hereditary validity with the full observation back gives the author's
native total pool triple. No separate threadwise total judgment is needed. -/
theorem closed_cl (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (raTotCl R T).ValidReg (.arr Y ((Designated.Ref.obsA T [Y] ⊤ ∅).star F) φ) r G)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A W T.Fml) ∈ G.sat (PUnit.unit : I.env [])) :
    RPoolTripleTotalV R.MR (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (plusR (R.upQ (fun _ => exitPostT F) ∅)) :=
  Proofs.closed_cl R nb hr entry

/-- Pointwise validity gives the identical total triple for the lower program. -/
theorem closed_below (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (raTotBelow R T).ValidReg (.arr Y ((Designated.Ref.obsA T [Y] ⊤ ∅).star F) φ) r G)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A W T.Fml) ∈ G.sat (PUnit.unit : I.env [])) :
    RPoolTripleTotalV R.MR (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (plusR (R.upQ (fun _ => exitPostT F) ∅)) :=
  closed_cl R nb (fun γ => pointwise_hereditary R (hr γ)) entry

end Region
end SSA.NativeRATotal
