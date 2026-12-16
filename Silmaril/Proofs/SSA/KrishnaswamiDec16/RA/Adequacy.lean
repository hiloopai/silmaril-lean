module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
  {r : CTmD16 T [] (.arr A) .reg} {Pre : Set W}

theorem CValidRegD16.proof_run_triple_ra (hr : CValidRegD16 (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTriple (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  RAV.safeRet_poolTriple (sem := T.sem) (fun h hh => by
    have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
      (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
    have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
      rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact ⟨supp h, subset_rfl, safeD_univD16 (hr PUnit.unit _ (hPre h hh) (supp h) hγ hp)⟩)
    (CValidRegD16.run_triple (mach_equivariant_of_over R) R.sc_w1 hr hPre)

theorem CValidRegTD16.proof_run_tripleTotal_ra
    (hr : CValidRegTD16 (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotal (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  RAV.safeRet_poolTripleTotal (sem := T.sem) (fun h hh => by
    have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
      (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
    have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
      rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    have hs := hr PUnit.unit _ (hPre h hh) (supp h) hγ hp ⊤ ∅ (Obs.allows_self _ _)
    unfold SafeAtTD16 at hs
    exact ⟨supp h, subset_rfl, hs.safeD.conseq (fun _ _ _ => trivial)
      fun _ _ ⟨_, h⟩ => h.elim⟩)
    (CValidRegTD16.run_tripleTotal (mach_equivariant_of_over R) R.sc_w1 hr hPre)

end Closed

end Ref

end SSA
