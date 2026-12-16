module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.TripleThread.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/TripleThread.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

section Smul

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
theorem proof_smul_bind_of (π : FinPerm 𝔸) {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {d d' : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y} (h : ∀ x, π • d x = d' (π • x)) :
    π • Tree.bind c d = Tree.bind (π • c) d' := by
  rw [Tree.smul_bind]
  congr 1
  funext x
  rw [h, smul_inv_smul]

omit [Infinite 𝔸] in
theorem proof_smul_node_of (π : FinPerm 𝔸) (k : (thrSigF 𝔸 Fml (asig 𝔸)).Kind)
    {v v' : (thrSigF 𝔸 Fml (asig 𝔸)).Arg k}
    {κ κ' : (thrSigF 𝔸 Fml (asig 𝔸)).Ret k → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hv : π • v = v') (h : ∀ r, π • κ r = κ' (π • r)) :
    π • Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨k, v⟩ κ =
      Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨k, v'⟩ κ' := by
  subst hv
  have e : (fun r => π • κ (π⁻¹ • r)) = κ' := funext fun r => by rw [h, smul_inv_smul]
  rw [← e]
  exact Tree.smul_node π (⟨k, v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ

end Smul

omit [Infinite 𝔸] in
theorem proof_smul_joinOp (π : FinPerm 𝔸) (a : 𝔸) : π • joinOp Fml a = joinOp Fml (π a) :=
  Tree.smul_op π _

omit [Infinite 𝔸] in
theorem proof_supports_joinOp {a : 𝔸} {D : Finset 𝔸} (ha : a ∈ D) :
    Supports (↑D : Set 𝔸) (joinOp Fml a) := fun π hπ => by
  rw [proof_smul_joinOp, hπ a ha]

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {X : Type} [Nominal 𝔸 X]
  {s : Finset 𝔸} {A : VAssn 𝔸 Fam Fml} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
  {B : X → VAssn 𝔸 Fam Fml}

theorem Protocols.ATriple.proof_fork {P Qf : Fml} {F : VAssn 𝔸 Fam Fml}
    {κ : (thrSigF 𝔸 Fml (asig 𝔸)).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    (hs : Supports (↑s : Set 𝔸)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ))
    (hP : RPrecise semR P)
    (hc : AThread semR app s (semR P) (κ (Sum.inr PUnit.unit)) Qf)
    (hp : ∀ a, Protocols.ATriple semR app (insert a s) (vstar F (hdlA Fam a Qf)) (κ (Sum.inl a)) B) :
    Protocols.ATriple semR app s (vstar (semR P) F)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ) B := by
  rintro D V p hsD hV ⟨pc, pp, hj, hpc, hpp⟩
  refine rSafeX_fork (supports_mono hsD hs) hV hP hpc hj fun a _ => ⟨?_, fun pp' hj' => ?_⟩
  · exact hc (insert a D) V pc (hsD.trans (Finset.subset_insert a D))
      (hV.trans (Finset.subset_insert a D)) hpc
  · exact hp a (insert a D) V pp' (Finset.insert_subset_insert a hsD)
      (hV.trans (Finset.subset_insert a D)) ⟨pp, _, hj', hpp, rfl⟩

theorem Protocols.ATriple.proof_join (hmono : semR.Mono) {a : 𝔸} {Qf : Fml} (ha : a ∈ s) :
    Protocols.ATriple semR app s (hdlA Fam a Qf) (joinOp Fml a) fun _ => semR Qf := by
  intro D V p hs hV hp
  have hp' : p = hdl (CMem 𝔸 Fam) a Qf := hp
  subst hp'
  refine rSafeX_join (proof_supports_joinOp (hs ha)) hV (Qf := Qf) (p₀ := emp)
    (join_comm (join_emp _)) fun Va pq hpq p' hj => ?_
  have e : pq = p' := join_func (join_comm (join_emp pq)) hj
  subst e
  refine rSafeX_ret_iff.2 ⟨fun π _ => Tree.smul_ret π _, ?_, hmono Qf Va (V ⊔ Va)
    (RA.View.le_sup_right V Va) hpq⟩
  refine (RA.View.supp_sup_subset V Va).trans (Finset.union_subset ?_ Finset.subset_union_right)
  exact hV.trans (Finset.subset_union_left.trans Finset.subset_union_left)

end Atomic

end RAV

end SSA
