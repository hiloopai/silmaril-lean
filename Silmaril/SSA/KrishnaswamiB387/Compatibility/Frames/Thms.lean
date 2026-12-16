module

public import Silmaril.SSA.KrishnaswamiB387.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Compatibility.Lock.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Compatibility.Total.Thms

/-!
# History frames in sequentially consistent triples

New Silmaril consequences of Neel Krishnaswami's `lean/SSA/RA/PoolAdequacy.lean`
and `RA/Adequacy.lean`. See `docs/ssa/guides/ssa-krishnaswami-b387.md`.
-/

public section

namespace SSA.RAV

open Nom SepAlg Pool Machine Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Comparison

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] {M : Machine 𝔸 S W}
  {R : Over M Mem} {X Fml : Type} [Nominal 𝔸 X] [Nominal 𝔸 Fml] [Nonempty Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸}

/-- For a closed return-safe program and a finitely supported postcondition,
the SC triple characterizes the RA triple keeping the exact memory frame. -/
theorem safeRet_poolTripleF_iff (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleF (St.init (Tree.forget c)) P Q ↔
      M.withSched.Triple (run (St.init (Tree.forget c))) P Q :=
  ⟨fun ht => ht.poolTriple.triple, safeRet_poolTripleF hQ hs⟩

/-- The same characterization for total correctness, including deadlock
and infinite runs. Neither direction assumes a fair scheduler. -/
theorem safeRet_poolTripleTotalF_iff (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : ∀ h ∈ P, ∃ D, supp h ⊆ D ∧ SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml)) :
    R.PoolTripleTotalF (St.init (Tree.forget c)) P Q ↔
      M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q :=
  ⟨fun ht => ht.poolTripleTotal.tripleTotal, safeRet_poolTripleTotalF hQ hs⟩

end Comparison

/-- The lock program admits any initial frame and satisfies the total
postcondition with that same history memory as frame. -/
theorem lockPool_totalF :
    (overT 𝔸).PoolTripleTotalF (lockPool 𝔸) {emp} (Machine.plus (exitPostTD16 Std.post2D16)) :=
  run_tripleTotal_stdB387 (fun h => h.1 rfl) (fun h => h.2 rfl)
    (Std.prog2_derD16 (Ax := fun _ _ _ _ => False) .tot) (by rintro _ rfl; exact ⟨rfl, rfl⟩)

/-- Even before renaming fresh outputs, the original memory occurs unchanged
as a subresource of the actual final memory. -/
theorem lockPool_exits_frame {V : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {x : Val 𝔸}
    (h : RPoolExits (overT 𝔸).MR (lockPool 𝔸, Views.init V) m B x m') :
    ∃ p, Join p m m' :=
  CDerOnD16.exits_frame_ra (overT 𝔸) Std.specs_validD16 (fun hd => hd.1 rfl) (fun hd => hd.2 rfl)
    (Std.prog2_derD16 (Ax := fun _ _ _ _ => False) .part) (Pre := {emp})
    (by rintro _ rfl; exact ⟨rfl, rfl⟩) (overT 𝔸).erase_emp ((overT 𝔸).cur_emp V) (join_comm (join_emp m)) h

end SSA.RAV
