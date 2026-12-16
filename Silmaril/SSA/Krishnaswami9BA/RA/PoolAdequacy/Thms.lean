module

public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

/-- The same for the total triples: an infinite run of the RA pool is, erased, one of the SC
scheduler, and so is a run that ends in a deadlock. -/
theorem Over.poolTripleTotal_of_tripleTotal9BA
    (hK : ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
      ¬ RPoolFaults R.MR (σ, Views.init V) m)
    (ht : M.withSched.TripleTotal (run σ) P Q) : R.PoolTripleTotal9BA σ P Q :=
  Over.proof_poolTripleTotal_of_tripleTotal9BA hK ht

/-! ## A closed program -/

section Closed

variable {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

/-- The same for the total triples. -/
theorem safeRet_poolTripleTotal9BA
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleTotal9BA (St.init (Tree.forget c)) P Q :=
  proof_safeRet_poolTripleTotal9BA hs ht

/-- The same for the total triples. -/
theorem safeRet_poolTripleTotalF9BA {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleTotalF9BA (St.init (Tree.forget c)) P Q :=
  ⟨safeRet_poolTripleF hQ hs ht.1, (safeRet_poolTripleTotal9BA hs ht).2⟩

end Closed

section Views

variable (R)

variable {R} {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

/-- The triple in the RA form gives the triple with the frame kept, for an SC postcondition with
a finite support that has the erasures of `QR`. -/
theorem Over.PoolTripleV.poolTripleF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hP : ∀ V p, R.erase p ∈ P → R.Cur V p → (V, p) ∈ PR)
    (hQR : ∀ x V p, (x, V, p) ∈ QR → (x, R.erase p) ∈ Q) (ht : R.PoolTripleV σ PR QR) :
    R.PoolTripleF σ P Q :=
  Over.PoolTripleV.proof_poolTripleF hQ hP hQR ht

theorem Over.PoolTripleTotalV.poolTripleTotalF {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hP : ∀ V p, R.erase p ∈ P → R.Cur V p → (V, p) ∈ PR)
    (hQR : ∀ x V p, (x, V, p) ∈ QR → (x, R.erase p) ∈ Q) (ht : R.PoolTripleTotalV σ PR QR) :
    R.PoolTripleTotalF9BA σ P Q :=
  ⟨ht.1.poolTripleF hQ hP hQR, fun _ hh V m hc => by
    obtain ⟨p, ⟨q, hq⟩, rfl, hcur⟩ := hc
    exact ht.2 V p q m (hP V p hh hcur) (join_comm hq)⟩

variable {Fml : Type} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {𝒬 : Set (X × Part 𝔸 W Fml)}

omit [Nominal 𝔸 X] [Nominal 𝔸 Fml] in
/-- The lift of the postcondition of the main thread, with a part of the memory, has the erasures
of `Machine.plus`. -/
theorem plusR_upQ_erase {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {p : Mem}
    (h : (x, V, p) ∈ plusR (R.upQ (fun _ => 𝒬) D)) : (x, R.erase p) ∈ Machine.plus 𝒬 := by
  obtain ⟨pm, τ, hq, r, hr⟩ := h
  exact ⟨R.erase pm, τ, hq.1, R.erase r, R.erase_join hr⟩

/-- The triple in the RA form for the lifts gives the triple with the frame kept. -/
theorem Over.PoolTripleV.poolTripleF_plus {sQ D : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) 𝒬)
    (ht : R.PoolTripleV σ (R.upPre P) (plusR (R.upQ (fun _ => 𝒬) D))) :
    R.PoolTripleF σ P (Machine.plus 𝒬) :=
  ht.poolTripleF (Machine.supports_plus hQ) (fun _ _ h hc => And.intro h hc)
    fun _ _ _ h => plusR_upQ_erase h

theorem Over.PoolTripleTotalV.poolTripleTotalF_plus {sQ D : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) 𝒬)
    (ht : R.PoolTripleTotalV σ (R.upPre P) (plusR (R.upQ (fun _ => 𝒬) D))) :
    R.PoolTripleTotalF9BA σ P (Machine.plus 𝒬) :=
  ht.poolTripleTotalF (Machine.supports_plus hQ) (fun _ _ h hc => And.intro h hc)
    fun _ _ _ h => plusR_upQ_erase h

variable [Nonempty Fml]

/-- **A closed program that is safe at the states of `P` for the postcondition `𝒬` has the triple
in the RA form, for the lifts.**  From `p · g` at a view `V` that is current for `p`, with the
erasure of `p` in `P`: no run of the RA pool faults, and each exit is, up to its names,
`(x₁, V₁, (pm · r) · g)`: the view `V₁` of the main thread is above `V`, and `(x₁, V₁, pm)` is in
the lift of `𝒬`: the view is current for the part `pm` of the main thread, whose erasure is in
`𝒬`.  The view need not be current for `r`, which the other threads and the locks have left. -/
theorem safeD_poolTripleV
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleV (St.init (Tree.forget c)) (R.upPre P) (plusR (R.upQ (fun _ => 𝒬) ∅)) :=
  proof_safeD_poolTripleV hs

/-- The same for the total triples: no run of the RA pool diverges and none ends in a deadlock,
since none of the SC scheduler does. -/
theorem safeD_poolTripleTotalV {Q₀ : Set (X × W)}
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧
      M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q₀) :
    R.PoolTripleTotalV (St.init (Tree.forget c)) (R.upPre P)
      (plusR (R.upQ (fun _ => 𝒬) ∅)) :=
  proof_safeD_poolTripleTotalV hs ht

end Views

end RAV

end SSA
