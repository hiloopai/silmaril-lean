module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidRo.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ValidRuns.proof_inter (h : ValidRuns M sem Post Sp D c p) (h' : ValidRuns M sem Post' Sp D c p) :
    ValidRuns M sem (fun D' => Post D' ∩ Post' D') Sp D c p :=
  ⟨h.sup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => by
    have hok := h.runs E D₁ q t T o hD hS hSo hF D' σ' q' hr
    have hok' := h'.runs E D₁ q t T o hD hS hSo hF D' σ' q' hr
    exact ⟨hok.nofault, fun s x r ho =>
      ⟨(hok.out s x r ho).1, (hok.out s x r ho).2, (hok'.out s x r ho).2⟩, hok.stop⟩⟩

theorem ValidRuns.proof_ret_mem (hW : NomSepAlg.W1 𝔸 W) {x : X} {w : W}
    (h : ValidRuns M sem Post (fun _ => ∅) D (Tree.ret x) (w, (emp : Tok 𝔸 Fml))) :
    ∃ D', D ⊆ D' ∧ (x, ((w, (emp : Tok 𝔸 Fml)) : Part 𝔸 W Fml)) ∈ Post D' := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  have hg : supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆
      D ∪ insert t₀ (supp ((w, (emp : Tok 𝔸 Fml)) : Part 𝔸 W Fml)) := by
    rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _
  have hS : Start (Env.still X (emp : Part 𝔸 W Fml))
      (D ∪ insert t₀ (supp ((w, (emp : Tok 𝔸 Fml)) : Part 𝔸 W Fml))) ⟨FMap.empty, FMap.empty⟩ t₀
      (w, (emp : Tok 𝔸 Fml)) none PUnit.unit :=
    start_still hg (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      ((Finset.subset_insert _ _).trans Finset.subset_union_right)
  have hF : FitsAt sem (Cfg.closed t₀ (Tree.ret x) (w, (emp : Tok 𝔸 Fml)) : Cfg 𝔸 S W Fml X)
      (emp : Part 𝔸 W Fml) (w, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed (join_emp _)
  have hV := h.valid hW Finset.subset_union_left hS (fun _ => rfl) ⟨_, hF⟩
  exact ⟨_, Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left),
    (hV.ret_out hF (FMap.val_single_self _ _)).2⟩

end Pool

end SSA
