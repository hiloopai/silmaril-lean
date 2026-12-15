module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSafe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## A share of a lock in a part -/

section Cells

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- A share of a lock is made held, or not held, in a part whose cell of the lock is held exactly
if the share is.  The cell of the part changes with it.  This is `cell_flip` for a part that need
not have the whole cell. -/
theorem cell_flip_part {ℓ : 𝔸} {c cz : LCell Fml} {e z : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some cz) (hs : c.held = cz.held) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld b), z.2.2.2) :=
  proof_cell_flip_part hj hz hs b

/-- A share of a lock in a part has the formula of the cell of the part, and the cell is held if
the share is. -/
theorem cell_sub_fml {ℓ : 𝔸} {c cz : LCell Fml} {z : Part 𝔸 W Fml} (h : Sub (cell W ℓ c) z)
    (hz : z.2.2.1.val ℓ = some cz) : cz.fml = c.fml ∧ (c.held = true → cz.held = true) :=
  proof_cell_sub_fml h hz

/-- If a share that is not held can be made held beside the rest of a part, the cell of the part
is not held. -/
theorem cell_plain_of_set {ℓ : 𝔸} {c cz : LCell Fml} {e z z₁ : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hj₁ : Join e (cell W ℓ (c.setHeld true)) z₁)
    (hz : z.2.2.1.val ℓ = some cz) (hc : c.held = false) : cz.held = false :=
  proof_cell_plain_of_set hj hj₁ hz hc

end Cells

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## What a node of each kind asks -/

namespace TAct

variable {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}

theorem fork_inv {a : 𝔸} {Q : Fml} (h : TAct sem T p (.fork a Q) T' p') :
    T.th.val a = none ∧ Join p (hdl W a Q) p' ∧ T' = T.thIns a (Q, .running) :=
  proof_fork_inv h

theorem stop_inv {a : 𝔸} {pq : Part 𝔸 W Fml} (h : TAct sem T p (.stop a pq) T' p') :
    ∃ Q, T.th.val a = some (Q, .running) ∧ pq ∈ sem Q ∧ Join pq p' p ∧
      T' = T.thIns a (Q, .stopped pq) := by
  cases h
  exact ⟨_, by assumption, by assumption, by assumption, rfl⟩

theorem join_inv {a : 𝔸} {pq : Part 𝔸 W Fml} (h : TAct sem T p (.join a pq) T' p') :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p ∧
      T.th.val a = some (Q, .stopped pq) ∧ Join p₀ pq p' ∧ T' = T.thDel a :=
  proof_join_inv h

theorem detach_inv {a : 𝔸} (h : TAct sem T p (.detach a) T' p') :
    ∃ (Q : Fml) (e : ThrE (Part 𝔸 W Fml)), Join p' (hdl W a Q) p ∧ (∀ pq ∈ sem Q, pq = emp) ∧
      T.th.val a = some (Q, e) ∧ e.part = emp ∧ T' = T.thDel a :=
  proof_detach_inv h

theorem newlock_inv {ℓ : 𝔸} {R : Fml} {pR : Part 𝔸 W Fml}
    (h : TAct sem T p (.newlock ℓ R pR) T' p') :
    ∃ p₀ : Part 𝔸 W Fml, Precise sem R ∧ T.lk.val ℓ = none ∧ pR ∈ sem R ∧ Join pR p₀ p ∧
      Join p₀ (cell W ℓ (LCell.full false R)) p' ∧ T' = T.lkIns ℓ (R, .free pR) :=
  proof_newlock_inv h

theorem acquire_inv {ℓ : 𝔸} {r : Part 𝔸 W Fml} (h : TAct sem T p (.acquire ℓ r) T' p') :
    ∃ (cl : LCell Fml) (p₀ p₁ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p ∧
      T.lk.val ℓ = some (cl.fml, .free r) ∧ Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧
      Join p₁ r p' ∧ T' = T.lkIns ℓ (cl.fml, .held) :=
  proof_acquire_inv h

theorem release_inv {ℓ : 𝔸} {pR : Part 𝔸 W Fml} (h : TAct sem T p (.release ℓ pR) T' p') :
    ∃ (cl : LCell Fml) (p₀ p₁ : Part 𝔸 W Fml), cl.held = true ∧ Join p₀ (cell W ℓ cl) p ∧
      T.lk.val ℓ = some (cl.fml, .held) ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧ T' = T.lkIns ℓ (cl.fml, .free pR) :=
  proof_release_inv h

theorem destroy_inv {ℓ : 𝔸} {r : Part 𝔸 W Fml} (h : TAct sem T p (.destroy ℓ r) T' p') :
    ∃ (R : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false R)) p ∧
      T.lk.val ℓ = some (R, .free r) ∧ Join p₀ r p' ∧ T' = T.lkDel ℓ :=
  proof_destroy_inv h

/-- A node makes no thread of the table running, but the one that it forks. -/
theorem running_of {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') {t : 𝔸} {Q : Fml}
    (hne : ∀ a Q', l = .fork a Q' → a ≠ t) (hr : T'.th.val t = some (Q, .running)) :
    T.th.val t = some (Q, .running) :=
  proof_running_of h hne hr

end TAct

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
  {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

namespace GoodQ

/-- A thread of a good pool is safe in another pool, knowing more, if it has its run token in the
other pool. -/
theorem safe_other (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} (hD : D ⊆ D') {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (htok : ∀ Q, σ.tok.val t = some Q → τ.tok.val t = some Q) :
    M.SafeD sem (Qr t) (τ.stopPost sem t) D' c p :=
  proof_safe_other hmono hG hD ht htok

/-- A pool in which one thread has taken a step is good, if the thread is safe with its new
part. -/
theorem of_setThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {D₁ : Finset 𝔸}
    (hpool : τ.pool = σ.pool) (hD : D ⊆ D') (hD₁ : D₁ ⊆ D') (hfit : Fits sem (τ.setThr t c' p') g)
    (htok : ∀ s Q, σ.tok.val s = some Q → τ.tok.val s = some Q)
    (hs : M.SafeD sem (Qr t) (σ.stopPost sem t) D₁ c' p') :
    GoodQ M sem Qr D' (τ.setThr t c' p') g :=
  proof_of_setThr hmono hG hpool hD hD₁ hfit htok hs

/-- A pool that a thread has left is good. -/
theorem of_dropThr (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodQ M sem Qr D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (hpool : τ.pool = σ.pool.erase t) (hD : D ⊆ D') (hfit : Fits sem τ g)
    (htok : ∀ s Q, s ≠ t → σ.tok.val s = some Q → τ.tok.val s = some Q) :
    GoodQ M sem Qr D' τ g :=
  proof_of_dropThr hmono hG hpool hD hfit htok

/-- **Lemma 0, no fault.**  No thread of a good pool faults. -/
theorem not_fault (hG : GoodQ M sem Qr D σ g) : ¬ Fault M sem σ g :=
  proof_not_fault hG

/-- **Lemma 0, a step.**  A step of a good pool, whose new names avoid the names known, gives a
good pool, which knows the names that the thread has learnt. -/
theorem step {t : 𝔸} {B N : Finset 𝔸} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQ M sem Qr D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : GoodQ M sem Qr (D ∪ N) σ' g :=
  proof_step hmono hG h hd

/-- **Lemma 0, a move.**  A move of the environment after which the pool fits keeps it good. -/
theorem move {l : MvLbl 𝔸 W Fml X} (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hG : GoodQ M sem Qr D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : GoodQ M sem Qr D σ' g' :=
  proof_move hmono hG h hfit

/-- **Lemma 0.**  A run of a good pool ends at a good pool. -/
theorem run {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂)
    (hr : Run M sem D σ g e D' σ' g') : GoodQ M sem Qr D σ g → GoodQ M sem Qr D' σ' g' :=
  proof_run hmono hr

end GoodQ

namespace Good

/-- **Lemma 0, a step.**  A step of a good pool, whose new names avoid the names known, gives a
good pool, which knows the names that the thread has learnt. -/
theorem step {t : 𝔸} {B N : Finset 𝔸} (hG : Good M sem D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : Good M sem (D ∪ N) σ' g :=
  GoodQ.step (fun _ _ _ _ => Set.Subset.rfl) hG h hd

/-- **Lemma 0, a move.**  A move of the environment after which the pool fits keeps it good. -/
theorem move {l : MvLbl 𝔸 W Fml X} (hG : Good M sem D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : Good M sem D σ' g' :=
  GoodQ.move (fun _ _ _ _ => Set.Subset.rfl) hG h hfit

/-- **Lemma 0.**  A run of a good pool ends at a good pool. -/
theorem run {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    (hr : Run M sem D σ g e D' σ' g') (hG : Good M sem D σ g) : Good M sem D' σ' g' :=
  GoodQ.run (fun _ _ _ _ => Set.Subset.rfl) hr hG

/-- **Lemma 0.**  A good pool is safe: no run of it, along any trace, has a fault. -/
theorem run_not_fault {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)} (hG : Good M sem D σ g)
    (hr : Run M sem D σ g e D' σ' g') : ¬ Fault M sem σ' g' :=
  GoodQ.not_fault (Good.run hr hG)

end Good

end Pool

end SSA
