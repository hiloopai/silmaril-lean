module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Forward
public import Silmaril.SSA.Refinement.ClosedOutcomes.Runs

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

-- Unlike the older induction in Neel Krishnaswami's RA/Closed.lean,
-- this induction needs no hypothesis about future SC scheduler faults.
-- At length zero the SC contradiction comes from this very pool cut.
theorem excludes_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (inv : Linked R sem Post t₀ g D c m σ) : ¬ RPoolFaults R.MR c m := by
  intro bad
  obtain ⟨n, hn⟩ := bad.faultsIn
  clear bad
  induction n generalizing c m D σ with
  | zero => exact inv.rel.no_fault (fault_erases inv hn)
  | succ n ih =>
    obtain ⟨_, _, _, hs, hd, tail⟩ := hn.avoid R.equivariant D
    obtain ⟨_, _, _, inv'⟩ := forward inv hs hd
    exact ih inv' tail

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸} {p f m : Mem} {V : RA.View 𝔸}

-- ValidRuns allows us to enlarge the initial reserve. Include both
-- parts and the thread id without enlarging or permuting the post.
theorem start (hv : ValidRuns M sem Post (fun _ => ∅) s c (R.erase p, emp))
    (hj : Join p f m) (hc : R.Cur V p) (t : 𝔸) :
    ∃ D, s ⊆ D ∧ Linked R sem Post t (R.erase f, emp) D
      (St.init (Tree.forget c), Views.init V) m (Cfg.closed t c (R.erase p, emp)) := by
  let k : Part 𝔸 W Fml := (R.erase p, emp)
  let g : Part 𝔸 W Fml := (R.erase f, emp)
  let D := insert t (s ∪ supp k ∪ supp g)
  have hsub : s ⊆ D := by intro a ha; simp [D, ha]
  have hk : supp k ⊆ D := by intro a ha; simp [D, ha]
  have hg : supp g ⊆ D := by intro a ha; simp [D, ha]
  refine ⟨D, hsub, init hv hsub (start_still hg (Finset.mem_insert_self ..) hk)
    (fitsAt_closed ⟨R.erase_join hj, join_emp emp⟩) ?_⟩
  exact ⟨p, ⟨f, join_comm hj⟩, rfl, hc⟩

theorem not_faults {h : W} (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp))
    (hc : R.CurAt V h m) : ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m := by
  obtain ⟨p, ⟨f, hj⟩, rfl, hp⟩ := hc
  obtain ⟨t⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨_, _, inv⟩ := start hv (join_comm hj) hp t
  exact excludes_faults inv

end SSA.Refinement.ClosedOver.Proofs
