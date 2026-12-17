module

public import Silmaril.Proofs.SSA.NativeRATotal.Schedule
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Defs
import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/-! Specialize the scheduler theorem to Neel Krishnaswami's closed-region
contract. The observation in the post discharges the last lockset. -/

public section
namespace SSA.NativeRATotal.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : Over I.Mt Mem) {T : ThrModel I.toInterpretation N}

variable {l : S.LTy} {Post : PostL T l} {D : Finset A} {c : T.Tr (I.lab l)}
  {P : Set (LPart A W T.Fml)}

variable {Pre : Set W} {Q : Set (I.lab l × Part A W T.Fml)} {o : Obs}

theorem total_at (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (valid : (raTotCl R T).ValidAt Post D c P) (allows : o.Allows ⊤ ∅)
    (entry : ∀ w ∈ Pre, ((w, emp), o) ∈ P)
    (finish : ∀ O y, y ∈ postPT Post o ∅ O → y ∈ Q ∧ O = ∅) :
    RPoolTripleTotalV R.MR (St.init c.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅)) := by
  apply total (lvl := T.lvl) R T.sem_smul (Model.mt_not_blocked nb)
  intro w hw
  let U := D ∪ supp ((w, emp) : Part A W T.Fml)
  have cert := (hereditary_iff R).1 valid _ (entry w hw) U
    Finset.subset_union_left Finset.subset_union_right ⊤ ∅ allows
  exact ⟨U, _, cert, fun O _ y h => finish O y h⟩

variable {Y : S.Ty} {φ : Fx} {G : CAssn T []} {F : CAssn T [Y]}
  {r : CTm T [] .nil (.arr Y) .reg}

theorem closed_cl (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (raTotCl R T).ValidReg (.arr Y ((Designated.Ref.obsA T [Y] ⊤ ∅).star F) φ) r G)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A W T.Fml) ∈ G.sat (PUnit.unit : I.env [])) :
    RPoolTripleTotalV R.MR (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (plusR (R.upQ (fun _ => exitPostT F) ∅)) := by
  apply total_at R nb (hr PUnit.unit) (Obs.allows_self _ _) entry
  rintro O y ⟨⟨a, b, ⟨empty, token⟩, post, join⟩, _⟩
  have lock : Join a.2 b.2 (Obs.obs ⊤ O) := join.2
  rw [token] at lock
  have bare : b.2 = Obs.none := (Obs.join_iff.mp lock).resolve_left (by rintro ⟨bad, _⟩; cases bad) |>.1
  rw [bare] at lock
  have clear := (Obs.obs.inj (join_func lock (Obs.join_none_right _))).2
  have part : Join a.1 b.1 y.2 := join.1
  rw [empty] at part
  refine ⟨?_, clear⟩
  show ((y.2, Obs.none) : LPart A W T.Fml) ∈ F.sat ((PUnit.unit, y.1) : I.env [Y])
  rw [join_func part (join_comm (join_emp b.1)), ← bare]
  exact post

end SSA.NativeRATotal.Proofs
