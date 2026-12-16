module

import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Thms
import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Old.Thms
import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Thms

/-! Silmaril clients of Neel Krishnaswami’s CAS and test-and-set lock rules at bed92cca. -/

open SSA Nom RAV RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {Q : Fam} {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

-- When the expected and desired values protect the same resources,
-- the caller retains its resources on either branch of CAS.
example {q : ℚ} {l : 𝔸} {w w' : Val 𝔸} (hm : semR.Mono) (hJ : J.Mono)
    (he : app Q w = app Q w') (hl : l ∈ s)
    (hw : supp (𝔸 := 𝔸) w ⊆ s) (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    ATriple semR app s (vstar (atTok Fml q l Q) J)
      (opA Fml (.inr .cas) (l, w, w')) (fun _ => vstar (atTok Fml q l Q) J) := by
  have h := ATriple.cas (app := app) (Q := Q) (q := q) (φ := fun _ => True) hm hJ hJ
    (fun _ => by rw [he]; exact vstar_comm) (fun _ _ => trivial) hl hw hw'
  refine h.conseq (Finset.Subset.refl _) (fun _ => Set.Subset.rfl) ?_
  rintro b V p ⟨t, j, hj, ht, hresult⟩
  rcases hresult with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> exact ⟨t, j, hj, ht, h⟩

-- The exchange loop can carry an independent resource that grows with the view.
example {q : ℚ} {l : 𝔸} {F : VAssn 𝔸 Fam Fml}
    (L : LockFam semR app Q J) (hm : semR.Mono) (hl : l ∈ s) (hF : F.Mono) :
    ATriple semR app s (vstar (atTok Fml q l Q) F) (lockAt Fml l)
      (fun _ => vstar (vstar (atTok Fml q l Q) J) F) :=
  (L.lock hm hl).frame hF

-- A model triple for a fresh lock discharges the preceding pool-safety theorem.
example [Nonempty Fml] {D : Finset 𝔸} {V : RA.View 𝔸} {p g z : APart 𝔸 Fam Fml}
    (L : LockFam semR app Q J) (hm : semR.Mono) (hQ : supp (𝔸 := 𝔸) Q ⊆ D)
    (hprec : ∀ u, RPrecise semR (app Q u)) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : p ∈ J V)
    (hj : SepAlg.Join p g z) (hc : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (Atomic.mach 𝔸) (St.init (Tree.forget (newlockAt Fml)), Views.init V) z.1.1 :=
  aSafe_not_faults (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    (L.newlock hm hQ hprec D V p (Finset.Subset.refl _) hV hp) hj hc hh hl hz

#check ATriple.readAt
#check LockFam.destroy
#check aSafe_iff_of_noAt
