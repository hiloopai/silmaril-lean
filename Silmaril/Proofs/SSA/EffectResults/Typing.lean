module

public import Silmaril.SSA.EffectResults.Defs
import Silmaril.Proofs.SSA.EffectResults.Outcomes
import Silmaril.Proofs.SSA.EffectResults.Predicates
import Silmaril.Proofs.SSA.EffectResults.Solo
import Silmaril.Proofs.SSA.EffectResults.Schedule

public section

namespace SSA.EffectResults.Proofs

open Nom SepAlg Machine Ref ClosedPoolSafety
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] (.arr A) .reg}
  {ε : 𝓔.E []} {μ : Mode} {π : Pred} {h g w : W}

theorem effect [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hv : CEffReg (EffSem.std hE hI hW hL) (.arr A Q φ) r P (𝓔.fx ε))
    (he : 𝓔.pred π ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) : Result r w π := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hk : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have ht := hv π (𝓔.has_fx.2 he) PUnit.unit _ hp (supp h) hγ hk
  have hEt := Model.mt_equivariant (I := I) hE
  have hIt := Model.mt_noInvent (I := I) hI hW
  have hPt := Model.mt_persAct (I := I) hL hW
  cases π with
  | det =>
    obtain ⟨hn, ho⟩ := pool_det hEt hIt hW hPt ht hj
    have hx := singleton_out ho
    rw [out_sub I.mt_sub.withSched ho.1] at hx
    exact ⟨solo_sub I.mt_sub hn (mt (faults_of_poolFaults hEt) ho.1), hx⟩
  | ro =>
    obtain ⟨hn, ho⟩ := pool_ro hEt hIt hW hPt ht hj
    have hx := readonly_out ho
    rw [out_sub I.mt_sub.withSched ho.1] at hx
    exact ⟨solo_sub I.mt_sub hn (mt (faults_of_poolFaults hEt) ho.1), hx⟩
  | nb =>
    obtain ⟨hn, ho⟩ := pool_nb hEt hW hPt ht subset_rfl hj
    have hf : ¬ I.Mt.withSched.Faults (run (closedPool r)) w := mt (poolFaults_of_faults hEt) hn
    have hx : I.Mt.withSched.Diverges (run (closedPool r)) w ∨
        ∃ o, I.Mt.withSched.ExitsTo (run (closedPool r)) w o := by
      rcases ho with hd | ⟨_, _, _, he⟩
      · exact .inl (diverges_of_poolDiverges hEt hd)
      · exact .inr ⟨_, _, _, _, exits_of_poolExits he, rfl⟩
    have hr := nonempty_out hf hx
    rw [out_sub I.mt_sub.withSched hf] at hr
    exact hr

end SSA.EffectResults.Proofs
