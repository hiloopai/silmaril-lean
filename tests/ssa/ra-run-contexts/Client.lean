module

import Silmaril.SSA.RARunContexts.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-!
# Invoke a hole after a fork and join

Neel Krishnaswami's N6 prefix cannot have a threadwise typing. Its
actual runs return the zero cell. Invoke the G1 fork/join or its serial
equivalent with this cell. Use a genuinely nongrowing intermediate post.
-/

namespace SSA.RARunContexts.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Nom SepAlg Pool
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

noncomputable section
local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local notation "R" => RAV.overT ℕ
local notation "M" => Designated.Ref.Model.Mt (model ℕ)

private abbrev cell0 (l : ℕ) := RunEffects.TotalInvariant.cell l 0
private abbrev arg (l : ℕ) : (model ℕ).env Γ × Obs := ((.unit, l), .obs ⊤ ∅)
private def known (l : ℕ) : Finset ℕ := insert l (supp (arg l) ∪ supp (cell0 l))
private abbrev Filling := Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) Γ K)

private def test (l : ℕ) (f : Filling) : T.Tr Unit :=
  Tree.bind (Refinement.NaturalOrder.N6.program l) (fun _ => f PUnit.unit (arg l))

-- At known sets omitting l, allow any returned part. These sets are
-- never used after the prefix, since l is already known at its entry.
private def mid (l : ℕ) (D : Finset ℕ) : Set (Unit × Part ℕ (Heap ℕ) T.Fml) :=
  {z | l ∈ D → z.2 = cell0 l}

private theorem nongrowing (l : ℕ) : ¬ Monotone (mid l) := by
  intro grows
  have h : ((), RunEffects.TotalInvariant.cell l 1) ∈ mid l ∅ := fun hl => (Finset.notMem_empty _ hl).elim
  have eq := grows (Finset.empty_subset {l}) h (Finset.mem_singleton_self l)
  have neq := congrArg (fun p : Part ℕ (Heap ℕ) T.Fml => p.1.val l) eq
  change (Heap.single l (.num 1)).val l = (Heap.single l (.num 0)).val l at neq
  rw [SSA.Std.single_val_self, SSA.Std.single_val_self] at neq
  cases neq

private theorem typedTest (l : ℕ) :
    V4b3f8f5b.SC.Pool.HoledRuns M T.sem (regTy post pre) (test l)
      (fun _ => Set.univ) (fun _ => ∅) (known l) (cell0 l) := by
  have hl : l ∈ known l := Finset.mem_insert_self _ _
  have ha : supp (arg l) ⊆ known l := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hp : supp (cell0 l) ⊆ known l := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hpre : (cell0 l, Obs.obs ⊤ ∅) ∈ pre.sat (.unit, l) := by
    obtain ⟨q, _, h, rfl, j⟩ := admits l
    rw [join_func j (join_emp q)]
    exact h.1
  have eq := RunCong.Closed.Examples.n6_equiv hl
  have ret : ValidRuns M T.sem (fun _ => {z | z.2 = cell0 l}) (fun _ => ∅) (known l)
      (Tree.ret ()) (cell0 l) :=
    ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => rfl)
  have v := (EquivR.validRuns_iff Heap.w1 (fun _ _ _ _ _ _ h => h) eq).2 ret
  refine .bind (Q₁ := mid l) (sΨ := known l) (Finset.Subset.refl _) ?_
    (.tree (v.conseq (fun _ _ h _ => h) (fun _ => subset_rfl))) ?_
  · intro s r supports π fix _
    have hs : FunSupports (X := (model ℕ).env Γ × Obs) (Y := T.Tr Unit) (↑s : Set ℕ) (r .unit) :=
      supports .unit
    exact (hs.apply_of Finset.subset_union_right
      ((supp_supports (arg l)).mono (Finset.coe_subset.mpr (ha.trans Finset.subset_union_left)))) π fix
  · intro D x p hd _ hm
    have he : p = cell0 l := hm (hd hl)
    subst p
    exact .hole (join_emp _) hpre (ha.trans hd) (hp.trans hd) (fun _ => Set.subset_univ _)

-- Normalize the intermediate post without changing the program.
example (l : ℕ) : HoledRuns M T.sem (regTy post pre) (test l)
    (fun _ => Set.univ) (fun _ => ∅) (known l) (cell0 l) :=
  toIndependent Heap.w1 (fun _ _ => monotone_const) (typedTest l) monotone_const

private theorem observed (l : ℕ) {V : RA.View ℕ} {m : RAV.Mem ℕ}
    (hc : (R).CurAt V (Heap.single l (.num 0)) m) :
    closed R (test l (regFill parallel)) V m = some {some (some (Res.mk ∅ ((), (R).erase m)))} := by
  have eq := regionEq R equation
  rw [eq.test (typedTest l) hc, (holed R T.sem_smul eq.right (typedTest l) hc).2]
  have ret : serial.den (.unit, l) = Tree.ret () := by
    rw [serial, den_seq_wk]
    exact Tree.ret_bind _ _
  have serialTest : test l (regFill serial) = Refinement.NaturalOrder.N6.program l := by
    change Tree.bind _ (fun _ => serial.den (.unit, l)) = _
    rw [ret]
    exact Tree.bind_ret _
  rw [serialTest]
  obtain ⟨_, hj⟩ := hc.sub_erase
  exact RunCong.Closed.Examples.n6_outPlus (join_comm hj)

end
end SSA.RARunContexts.Example
