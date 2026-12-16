module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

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

omit [Nonempty T.Fml] in
theorem CValidRegD16.proof_safeRet (hr : CValidRegD16 (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    Pool.SafeRetRev I.Mt T.sem (supp h) (r.den (PUnit.unit : I.env []))
      ((h, emp) : Part 𝔸 W T.Fml) := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  exact safeD_univD16 (hr PUnit.unit _ hh (supp h) hγ hp)

theorem CValidRegTD16.proof_run_tripleTotal_raB387
    (hr : CValidRegTD16 (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalF (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  RAV.safeRet_poolTripleTotalF (sem := T.sem)
    (Machine.supports_plus (supports_exitPostTD16 Q)) (fun h hh => by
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
