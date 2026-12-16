module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Act.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Act

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Act.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem smul_wr (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) : π • wr m l t ht v V = wr (π • m) (π l) t ht (π • v) (π • V) :=
  proof_smul_wr π m l t ht v V

omit [Infinite 𝔸] in
/-- The erasure of the memory with a new entry: the heap with the value at `l`. -/
theorem erase_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    erase (wr m l t ht v V) = (erase m).set l v := by
  unfold wr
  rw [erase_insert, Hist.lastVal_one]

/-- The names of the memory with a new entry. -/
theorem supp_wr_subset (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (wr m l t ht v V) ⊆ insert l (supp m ∪ (supp v ∪ supp V)) :=
  proof_supp_wr_subset m l t ht v V

/-- The names of the value and of the view of the new entry are names of the memory, or `l`. -/
theorem supp_subset_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) v ∪ supp V ⊆ insert l (supp (wr m l t ht v V)) :=
  proof_supp_subset_wr m l t ht v V

/-- A new entry at a location that the frame does not have. -/
theorem join_wr {h g w : Mem 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∉ g.dom) (t : ℕ) (ht : 0 < t)
    (v : Val 𝔸) (V : RA.View 𝔸) : Join (wr h l t ht v V) g (wr w l t ht v V) :=
  proof_join_wr hj hl t ht v V

/-! ## The steps -/

/-- `read`, where the view has seen the last entry. -/
theorem step_read {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : h.lastTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m =
      some ({Res.mk ∅ ((h.lastVal, V ⊔ h.lastVw), m)} :
        Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))) :=
  proof_step_read e hV

/-- `read` faults at a location with no history. -/
theorem step_read_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none :=
  proof_step_read_none e

/-- `read` faults if the view has not seen the last entry: a data race. -/
theorem step_read_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.lastTs) : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = none :=
  proof_step_read_race e hV

/-- `write`, where the view has seen the first entry. -/
theorem step_write {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m =
      some ({o | ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧
        o = Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V)} :
        Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))) :=
  proof_step_write e hV

theorem step_write_none {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = none :=
  proof_step_write_none e

/-- `write` faults if the view has not seen the first entry: a data race. -/
theorem step_write_race {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : V.ts l < h.firstTs) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = none :=
  proof_step_write_race e hV

theorem step_alloc (v : Val 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m =
      some ({o | ∃ l t, ∃ ht : 0 < t, l ∉ supp (𝔸 := 𝔸) m ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        l ∉ supp (𝔸 := 𝔸) V ∧ o = Res.mk {l} ((l, V.set l t), wr m l t ht v V)} :
        Set (Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸))) :=
  proof_step_alloc v V m

/-- `free`, where the view has seen the first entry. -/
theorem step_free {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m =
      some ({Res.mk ∅ ((PUnit.unit, V), FMap.erase m l)} :
        Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))) :=
  proof_step_free e hV

theorem step_free_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} (e : m.val l = none) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = none :=
  proof_step_free_none e

/-- `free` faults if the view has not seen the first entry: a data race. -/
theorem step_free_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩)
    (hV : V.ts l < h.firstTs) : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = none :=
  proof_step_free_race e hV

theorem step_flip (u : PUnit) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m =
      some ({o | o = Res.mk ∅ ((Sum.inl PUnit.unit, V), m) ∨
        o = Res.mk ∅ ((Sum.inr PUnit.unit, V), m)} :
        Set (Res 𝔸 (((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸))) :=
  proof_step_flip u V m

/-- A `read` that does not fault: the location has a history, and the view has seen its last
entry. -/
theorem read_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.lastTs ≤ V.ts l :=
  proof_read_ne_none h0

/-- A `write` that does not fault: the location has a history, and the view has seen its first
entry. -/
theorem write_ne_none {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_write_ne_none h0

/-- A `free` that does not fault: the location has a history, and the view has seen its first
entry. -/
theorem free_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_free_ne_none h0

/-! ## What an outcome is -/

/-- An outcome of `read`: the value of the last entry, the join with its view, and the memory. -/
theorem read_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸} {b : Val 𝔸}
    {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    h.lastTs ≤ V.ts l ∧ B = ∅ ∧ b = h.lastVal ∧ V' = V ⊔ h.lastVw ∧ m' = m :=
  proof_read_mem e hstep hmem hsub

/-- An outcome of `write`: a timestamp above the view and the history, and the memory with the
one entry at it. -/
theorem write_mem {l : 𝔸} {v : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : PUnit} {O : Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧
      m' = wr m l t ht v V :=
  proof_write_mem e hstep hmem hsub

/-- An outcome of `alloc`: the name is new to the memory, to the value and to the view. -/
theorem alloc_mem {v : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {b : 𝔸}
    {O : Set (Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    B = {b} ∧ b ∉ supp (𝔸 := 𝔸) m ∧ b ∉ supp (𝔸 := 𝔸) v ∧ b ∉ supp (𝔸 := 𝔸) V ∧
      ∃ t, ∃ ht : 0 < t, V' = V.set b t ∧ m' = wr m b t ht v V :=
  proof_alloc_mem hstep hmem hsub

/-- An outcome of `free`: the memory without the location. -/
theorem free_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸} {b : PUnit}
    {O : Set (Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ V' = V ∧ m' = FMap.erase m l :=
  proof_free_mem e hstep hmem hsub

/-- An outcome of `flip`: either injection; the view and the memory are as they were. -/
theorem flip_mem {u : PUnit} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {b : PUnit ⊕ PUnit}
    {O : Set (Res 𝔸 (((PUnit ⊕ PUnit) × RA.View 𝔸) × Mem 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOpD16.flip, (u, V)⟩ m = some O) (hmem : Res.mk B ((b, V'), m') ∈ O)
    (hsub : B ⊆ supp ((b, V'), m')) : B = ∅ ∧ V' = V ∧ m' = m :=
  proof_flip_mem hstep hmem hsub

/-! ## (RA-M): the machine is equivariant -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_val_none {π : FinPerm 𝔸} {m : Mem 𝔸} {l : 𝔸} (e : m.val l = none) :
    (π • m).val (π l) = none :=
  proof_smul_val_none e

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_val_some {π : FinPerm 𝔸} {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    (π • m).val (π l) = some ⟨π • h⟩ :=
  proof_smul_val_some e

theorem smul_out_wr (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) :
    π • (Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V) :
        Res 𝔸 ((PUnit × RA.View 𝔸) × Mem 𝔸)) =
      Res.mk ∅ ((PUnit.unit, (π • V).set (π l) t), wr (π • m) (π l) t ht (π • v) (π • V)) :=
  proof_smul_out_wr π m l t ht v V

theorem smul_out_alloc (π : FinPerm 𝔸) (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) :
    π • (Res.mk {l} ((l, V.set l t), wr m l t ht v V) : Res 𝔸 ((𝔸 × RA.View 𝔸) × Mem 𝔸)) =
      Res.mk {π l} ((π l, (π • V).set (π l) t), wr (π • m) (π l) t ht (π • v) (π • V)) :=
  proof_smul_out_alloc π m l t ht v V

/-- The machine is equivariant. -/
theorem equivariant : (mach 𝔸).Equivariant :=
  proof_equivariant

/-! ## (RA-M): the machine invents no name -/

/-- The names of an action at a view: those of the argument and of the view. -/
theorem supp_act (k : SEOpD16) (a : Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k)) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (⟨k, (a, V)⟩ : (asig 𝔸).Act) = supp a ∪ supp V :=
  (ActSig.supp_act _).trans (supp_prod a V)

/-- The machine invents no name. -/
theorem noInvent : (mach 𝔸).NoInvent :=
  proof_noInvent

/-! ## (RA-M): no action blocks -/

/-- No action of the machine blocks: (I0). -/
theorem not_blocked (a : (asig 𝔸).Act) (m : Mem 𝔸) : (mach 𝔸).step a m ≠ some ∅ :=
  proof_not_blocked a m

/-! ## (RA-L): every action is local -/

theorem localAct_read (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.read, (l, V)⟩ :=
  proof_localAct_read l V

theorem localAct_write (l : 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨SEOpD16.write, ((l, v), V)⟩ :=
  proof_localAct_write l v V

theorem localAct_alloc (v : Val 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.alloc, (v, V)⟩ :=
  proof_localAct_alloc v V

theorem localAct_free (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.free, (l, V)⟩ :=
  proof_localAct_free l V

theorem localAct_flip (u : PUnit) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨SEOpD16.flip, (u, V)⟩ :=
  proof_localAct_flip u V

/-- Every action of the machine, at every view, is local: (I9). -/
theorem localAct : ∀ a : (asig 𝔸).Act, (mach 𝔸).LocalAct a :=
  proof_localAct

end RAV

end SSA
