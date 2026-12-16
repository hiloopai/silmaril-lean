module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
theorem Over.poolTripleTotal_of_tripleTotal
    (hK : ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
      ¬ RPoolFaults R.MR (σ, Views.init V) m)
    (ht : M.withSched.TripleTotal (run σ) P Q) : R.PoolTripleTotal σ P Q :=
  Over.proof_poolTripleTotal_of_tripleTotal hK ht

/-- The SC scheduler has the triples of the RA pool: a state is the erasure of its lift, at a
view that is current for it. -/
theorem Over.PoolTriple.triple (ht : R.PoolTriple σ P Q) : M.withSched.Triple (run σ) P Q :=
  Over.PoolTriple.proof_triple ht

/-! ## A closed program -/

section Closed

variable {Fml : Type} [Nominal 𝔸 Fml] [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

/-- **A closed program that is safe at the states of `P` has, on the RA pool, the triples that it
has on the SC scheduler.**  The tree is safe with each part `(h, ∅)`, `h` in `P`, and does not
stop its thread. -/
theorem safeRet_poolTriple
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.Triple (run (St.init (Tree.forget c))) P Q) :
    R.PoolTriple (St.init (Tree.forget c)) P Q :=
  Over.poolTriple_of_triple (fun h hh _ _ hc => by
    obtain ⟨D, hD, hsafe⟩ := hs h hh
    exact safeRet_not_rfaults hsafe hD hc) ht

/-- The same for the total triples. -/
theorem safeRet_poolTripleTotal
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q) :
    R.PoolTripleTotal (St.init (Tree.forget c)) P Q :=
  Over.poolTripleTotal_of_tripleTotal (fun h hh _ _ hc => by
    obtain ⟨D, hD, hsafe⟩ := hs h hh
    exact safeRet_not_rfaults hsafe hD hc) ht

end Closed

section Holes

variable {Fml : Type} [Nominal 𝔸 Fml] {H : ActSig.{0}} [∀ k, Nominal 𝔸 (H.Arg k)]
  [∀ k, Nominal 𝔸 (H.Ret k)]

variable [Nonempty Fml] {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- A program with holes that is safe at the types, filled by a filling that has the types: on
the RA pool `out_RA`, erased, is `out` of the SC scheduler, and it is not a fault. -/
theorem HoledRev.outR_erase {X : Type} [Nominal 𝔸 X]
    {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {h : W} {V : RA.View 𝔸} {m : Mem} (hr : Fill.HasRev M sem ty s r)
    (hΦ : HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml)) (hs : s ⊆ D)
    (hh : supp h ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r)), Views.init V) m ∧
      (outR R.MR (St.init (Tree.forget (Φ r)), Views.init V) m).map
          (fun O => Option.map R.eraseRun '' O) =
        M.withSched.out (run (St.init (Tree.forget (Φ r)))) (R.erase m) :=
  HoledRev.proof_outR_erase hr hΦ hs hh hc

/-- **(RA-E).**  Equality by programs with holes on the RA machine is equality by programs with
holes of the SC scheduler.  So two fillings that are `≃` at the types (`Pool.Fill.ctxEq`, (P6)) can
be exchanged in any program that is run on the RA machine, with the same outcomes after
erase. -/
theorem Over.ctxEq_iff : R.CtxEq sem ty s r r' ↔ Fill.CtxEqRev M sem ty s r r' :=
  Over.proof_ctxEq_iff

/-- For fillings that are equal by programs with holes on the RA machine, no run of a program
with holes that is safe at the types faults on the RA pool, with either filling. -/
theorem Over.CtxEq.not_rfaults (he : R.CtxEq sem ty s r r') {X : Type} [Nominal 𝔸 X]
    {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {h : W} {V : RA.View 𝔸} {m : Mem}
    (hΦ : HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml)) (hs : s ⊆ D)
    (hh : supp h ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r)), Views.init V) m ∧
      ¬ RPoolFaults R.MR (St.init (Tree.forget (Φ r')), Views.init V) m :=
  ⟨(HoledRev.outR_erase he.1 hΦ hs hh hc).1, (HoledRev.outR_erase he.2.1 hΦ hs hh hc).1⟩

end Holes

end RAV

end SSA
