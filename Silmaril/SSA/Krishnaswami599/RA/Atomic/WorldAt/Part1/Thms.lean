module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.RA.Atomic.WorldAt.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## A history and a cell, in a part and in the whole -/

section Tokens

variable {l : 𝔸} {z : APart 𝔸 Fam Fml}

/-- A history at a location that has none composes with any part. -/
theorem join_hpt_of_not_mem (h : Hist 𝔸) (hl : l ∉ z.1.1.dom) :
    Join z (hpt Fam Fml l h) ((z.1.1.insert l ⟨h⟩, z.1.2), z.2) :=
  proof_join_hpt_of_not_mem h hl

/-- A part without one of its histories. -/
theorem join_hpt_erase {h : Hist 𝔸} (e : z.1.1.val l = some ⟨h⟩) :
    Join (((z.1.1.erase l, z.1.2), z.2) : APart 𝔸 Fam Fml) (hpt Fam Fml l h) z :=
  proof_join_hpt_erase e

/-- A whole with a history at `l` in a part of it has that history. -/
theorem hpt_sub {h : Hist 𝔸} (hs : Sub (hpt Fam Fml l h) z) : z.1.1.val l = some ⟨h⟩ :=
  proof_hpt_sub hs

/-- The history of a location is replaced by another: the rest is as it was. -/
theorem hpt_replace {e : APart 𝔸 Fam Fml} {h : Hist 𝔸} (hj : Join e (hpt Fam Fml l h) z)
    (h' : Hist 𝔸) : Join e (hpt Fam Fml l h') ((z.1.1.insert l ⟨h'⟩, z.1.2), z.2) :=
  proof_hpt_replace hj h'

/-- A cell at a location that has none composes with any part. -/
theorem join_acell_of_not_mem (c : ACell Fam) (hl : l ∉ z.1.2.dom) :
    Join z (acell Fml l c) ((z.1.1, z.1.2.insert l c), z.2) :=
  proof_join_acell_of_not_mem c hl

/-- A part without one of its cells. -/
theorem join_acell_erase {c : ACell Fam} (e : z.1.2.val l = some c) :
    Join (((z.1.1, z.1.2.erase l), z.2) : APart 𝔸 Fam Fml) (acell Fml l c) z :=
  proof_join_acell_erase e

/-- A whole with a cell of `l` in a part of it has a cell of `l`: that one, or one that it is a
piece of. -/
theorem acell_sub {c : ACell Fam} (hs : Sub (acell Fml l c) z) :
    ∃ cz, z.1.2.val l = some cz ∧ (cz = c ∨ ∃ c₀, Cell.cjoin c₀ c cz) :=
  proof_acell_sub hs

/-- If the whole has the whole cell `(1, Q, t)` at `l`, a piece of it has the family `Q` and the
first timestamp `t`. -/
theorem acell_sub_full {c : ACell Fam} {Q : Fam} {t : ℕ} (hs : Sub (acell Fml l c) z)
    (hz : z.1.2.val l = some (ACell.full Q t)) : c.fam = Q ∧ c.t0 = t :=
  proof_acell_sub_full hs hz

/-- The whole cell in a part is the cell of the whole. -/
theorem acell_full_sub {Q : Fam} {t : ℕ} (hs : Sub (acell Fml l (ACell.full Q t)) z) :
    z.1.2.val l = some (ACell.full Q t) :=
  proof_acell_full_sub hs

end Tokens

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

/-- With no atomic location: the extension has nothing, and the whole has no cell. -/
theorem atInv_emp {zm : CMem 𝔸 Fam} (hz : zm.2 = FMap.empty) :
    AtInv semR app (emp : APart 𝔸 Fam Fml) zm :=
  ⟨∅, fun _ => emp, BigJoin.empty, fun l hl => (Finset.notMem_empty l hl).elim,
    fun l _ => by rw [hz, FMap.val_empty]⟩

/-- The invariant reads only the cells of the whole. -/
theorem AtInv.congr {x : APart 𝔸 Fam Fml} {zm zm' : CMem 𝔸 Fam} (hI : AtInv semR app x zm)
    (e : zm'.2 = zm.2) : AtInv semR app x zm' := by
  obtain ⟨locs, part, h1, h2, h3⟩ := hI
  exact ⟨locs, part, h1, fun l hl => by rw [e]; exact h2 l hl, fun l hl => by rw [e]; exact h3 l hl⟩

/-- A thread with a piece of the cell of `l`: `l` is an atomic location of the world, the piece
has its family and its first timestamp, the memory has its history, and the part of the thread
composes with the part that the last entry holds. -/
theorem AtInv.at {x G Gx p z : APart 𝔸 Fam Fml} {l : 𝔸} {c : ACell Fam}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hc : Sub (acell Fml l c) p) :
    ∃ (locs : Finset 𝔸) (part : 𝔸 → APart 𝔸 Fam Fml) (h : Hist 𝔸)
      (ρ rest rG pρ E₀ : APart 𝔸 Fam Fml), l ∈ locs ∧ BigJoin part (locs.erase l) rest ∧
      (∀ l' ∈ locs, l' ≠ l → ∃ (Q : Fam) (h : Hist 𝔸) (ρ : APart 𝔸 Fam Fml),
        AtOk semR app l' Q h ρ (part l') ∧ z.1.2.val l' = some (ACell.full Q h.firstTs)) ∧
      (∀ l' ∉ locs, z.1.2.val l' = none) ∧ AtOk semR app l c.fam h ρ (part l) ∧
      c.t0 = h.firstTs ∧ z.1.2.val l = some (ACell.full c.fam h.firstTs) ∧
      z.1.1.val l = some ⟨h⟩ ∧ Join rest G rG ∧ Join p ρ pρ ∧ Join pρ rG E₀ ∧
      Join E₀ (hpt Fam Fml l h) z :=
  AtInv.proof_at hI hxG hj hc

/-- An atomic location gets a history and a part for its last entry: the thread gives the part and
keeps the rest. -/
theorem atInv_update {locs : Finset 𝔸} {part : 𝔸 → APart 𝔸 Fam Fml}
    {rest rG pρ E₀ z G : APart 𝔸 Fam Fml} {l : 𝔸} {Q : Fam} {h : Hist 𝔸} (hl : l ∈ locs)
    (hrest : BigJoin part (locs.erase l) rest)
    (hoth : ∀ l' ∈ locs, l' ≠ l → ∃ (Q : Fam) (h : Hist 𝔸) (ρ : APart 𝔸 Fam Fml),
      AtOk semR app l' Q h ρ (part l') ∧ z.1.2.val l' = some (ACell.full Q h.firstTs))
    (hnone : ∀ l' ∉ locs, z.1.2.val l' = none)
    (hcell : z.1.2.val l = some (ACell.full Q h.firstTs)) (h7 : Join rest G rG)
    (h10 : Join pρ rG E₀) (hE : Join E₀ (hpt Fam Fml l h) z) {h' : Hist 𝔸}
    {pQ' p' : APart 𝔸 Fam Fml} (hq : Join pQ' p' pρ) (hf : h'.firstTs = h.firstTs)
    (hch : h'.Chain) (hlast : pQ' ∈ semR (app Q h'.lastVal) h'.lastVw)
    (hsat : ∀ t e, h'.msg t = some e → Sat semR (app Q e.1))
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    ∃ x' Gx' : APart 𝔸 Fam Fml, Join x' G Gx' ∧
      Join p' Gx' ((z.1.1.insert l ⟨h'⟩, z.1.2), z.2) ∧
      AtInv semR app x' (z.1.1.insert l ⟨h'⟩, z.1.2) :=
  proof_atInv_update hl hrest hoth hnone hcell h7 h10 hE hq hf hch hlast hsat hprec

/-- The names of an outcome of a step are names of the action, of the memory, or new. -/
theorem actStep_supp {a : (asigV 𝔸).Act} {m m' : Mem 𝔸} {B : Finset 𝔸}
    {b : (asigV 𝔸).Ret a.kind} (h : (mach 𝔸).ActStep a m B b m') :
    supp (𝔸 := 𝔸) (b, m') ⊆ supp a ∪ supp m ∪ B :=
  proof_actStep_supp h

/-- The names of an action at a view. -/
theorem supp_actV (k : (asig 𝔸).Kind) (a : (asig 𝔸).Arg k) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (⟨k, (a, V)⟩ : (asigV 𝔸).Act) = supp a ∪ supp V :=
  proof_supp_actV k a V

/-- The names of an outcome of a step from the memory of a whole whose names are known, at a view
and with an argument whose names are known: they are known, or new. -/
theorem actStep_names {k : (asig 𝔸).Kind} {a : (asig 𝔸).Arg k} {V V' : RA.View 𝔸}
    {z : APart 𝔸 Fam Fml} {D B : Finset 𝔸} {b : (asig 𝔸).Ret k} {m' : Mem 𝔸}
    (h : (mach 𝔸).ActStep (⟨k, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m')
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D) :
    supp (𝔸 := 𝔸) m' ⊆ D ∪ B ∧ supp (𝔸 := 𝔸) V' ⊆ D ∪ B :=
  proof_actStep_names h hz hV ha

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

/-- **(RA-K), `alloc_at`.** -/
theorem extra_allocAt {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hc : allocAtHolds599 semR app v D V p K) :
    (mach 𝔸).step (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' :=
  proof_extra_allocAt hI hxG hj hz hV hv hc

/-- **(RA-K), `cas`.**  It does not fault: the location has a history, and the view has seen its
first entry.  A `cas` that failed read an entry, whose value is satisfiable.  A `cas` that wrote
read the last entry (the history is a chain), whose part the thread takes. -/
theorem extra_cas {a : 𝔸 × Val 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : casHolds semR app a D V p K) :
    (mach 𝔸).step (⟨.inr .cas, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .cas, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' :=
  proof_extra_cas hI hxG hj hz hV ha hc

/-- **(RA-K), `xchg`.**  The case of a `cas` that wrote, with the value of the last entry in the
place of the value compared. -/
theorem extra_xchg {a : 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : xchgHolds semR app a D V p K) :
    (mach 𝔸).step (⟨.inr .xchg, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .xchg, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' :=
  proof_extra_xchg hI hxG hj hz hV ha hc

/-- **(RA-K), `unshare`.**  The thread has the whole cell, so the world has the location.  The step
reads the last entry.  The thread takes its part, and the location with one entry; the world has
nothing of the location after. -/
theorem extra_unshare {l : 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) l ⊆ D)
    (hc : unshareHolds semR app l D V p K) :
    (mach 𝔸).step (⟨.inr .unshare, (l, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .unshare, (l, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' :=
  proof_extra_unshare hI hxG hj hz hV ha hc

/-! ## The extension, and the world of the stage -/

variable (semR app) in
/-- Dispatch the atomic cases of the world extension. -/
theorem atExt_extra : ∀ {k : (asig 𝔸).Kind} {C : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml k}, atFam599 semR app k = some C →
    ∀ {v : (asig 𝔸).Arg k} {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : Part 𝔸 (CMem 𝔸 Fam) Fml}
      {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret k)},
      AtInv semR app x z.1 → Join x G Gx → Join p Gx z → supp (𝔸 := 𝔸) z ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
      supp (𝔸 := 𝔸) v ⊆ D → C.holds v D V p K →
      (mach 𝔸).step (⟨k, (v, V)⟩ : ((asig 𝔸).withView 𝔸).Act) ((besideC 𝔸 Fam).mem z.1) ≠ none ∧
        ∀ (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
          (mach 𝔸).ActStep (⟨k, (v, V)⟩ : ((asig 𝔸).withView 𝔸).Act) ((besideC 𝔸 Fam).mem z.1) B (b, V') m' →
          Disjoint B D →
          ∃ (D' : Finset 𝔸) (p' x' Gx' : Part 𝔸 (CMem 𝔸 Fam) Fml) (zm' : (CMem 𝔸 Fam)), D ⊆ D' ∧ K D' V' b p' ∧
            Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧ (besideC 𝔸 Fam).mem zm' = m' ∧ AtInv semR app x' zm' ∧
            supp (𝔸 := 𝔸) zm' ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D' :=
  @proof_atExt_extra 𝔸 _ _ Fam Fml _ _ semR app

variable (semR app) in
/-- **The extension of the world for the atomic locations.** -/
def atExt : WExt (besideC 𝔸 Fam) (atFam599 semR app) where
  Inv := AtInv semR app
  base _ hI hstep := hI.congr (ActStep.ofC hstep).1
  extra := @atExt_extra 𝔸 _ _ Fam Fml _ _ semR app

variable {X : Type} [Nominal 𝔸 X]

variable (semR app) in
/-- **The world of the stage**: the world of the RA pool on the machine with atomic locations,
with the invariant of the atomic locations. -/
abbrev AGood (Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X) (Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml) :=
  Good (X := X) (besideC 𝔸 Fam) semR (atExt semR app) Qm Spm

variable {Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g : APart 𝔸 Fam Fml} {σ : St 𝔸 (asig 𝔸) X} {𝒱 : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml X}

/-- **(RA-K), no fault.**  A good configuration of the RA pool on the machine with atomic
locations does not fault.  A race is a fault of this machine: there is none. -/
theorem AGood.not_fault (h : AGood semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFault (mach 𝔸) (σ, 𝒱) m :=
  Good.not_fault h

/-- **(RA-K), a step.**  Each step of the RA pool on the machine with atomic locations, with new
names that avoid the names known, keeps the world. -/
theorem AGood.step (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {c c' : St 𝔸 (asig 𝔸) X × Views 𝔸}
    {B : Finset 𝔸} (h : AGood semR app Qm Spm g D c.1 c.2 m d z)
    (hstep : RPoolStep (mach 𝔸) c m B c' m') (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧ AGood semR app Qm Spm g D' c'.1 c'.2 m' d' z' :=
  Good.step cmem_w1 hQm hSpm h hstep hB

/-- **(RA-K) for the RA pool with atomic locations.**  From a good configuration no run faults:
no run has a race, and no run fails the check of a thread node. -/
theorem AGood.not_faults (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : AGood semR app Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFaults (mach 𝔸) (σ, 𝒱) m :=
  Good.not_faults equivariant cmem_w1 hQm hSpm h

end Atomic

end RAV

end SSA
