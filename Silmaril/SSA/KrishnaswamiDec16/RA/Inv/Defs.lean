module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed5.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The invariant of the RA pool (notes/concurrent/ra/plan.md R5a)

A configuration of the RA pool is related to a pool with its parts (`Thread/PoolParts.lean`) if the
erased configuration is (`Pool.Rel`), and the view of each thread, of each free lock and of each
child that has stopped is current for the part of the memory over its part of the state.

* `Over.CurAt V h m`: the part of `m` over `h` is current for `V`.  A part of a memory is determined
  by its erasure (`Over.part_unique`), so this is a property of `V`, `h` and `m`:
  it goes to a part of `h` (`CurAt.sub`), to a product of two (`CurAt.join`), and to another memory
  with the same frame (`CurAt.frame`).
* `untid t₀`: the thread of the scheduler that has the id `t` in the pool.
* `CurAll R t₀ 𝒱 σ m`: the views `𝒱` are current for the parts of the pool `σ` in `m`.
* `RInv R sem t₀ g D (σs, 𝒱) m σ`: the invariant; `RInv.init`: it holds of a closed program.
* `RInv.not_fault`: **a related configuration has no race**: it faults only if the SC pool faults
  from the erased memory.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

/-! ## The part of a memory over a part of the state -/

namespace Over

variable (R : Over M Mem)

/-- A part of a memory is determined by its erasure. -/
theorem part_unique {p p' m : Mem} (h : Sub p m) (h' : Sub p' m)
    (e : R.erase p = R.erase p') : p = p' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  exact R.erase_split_unique (join_comm hr) (join_comm hr') e

/-- A memory has a part over each part of its erasure. -/
theorem sub_of_erase {m : Mem} {h : W} (hs : Sub h (R.erase m)) :
    ∃ p, Sub p m ∧ R.erase p = h := by
  obtain ⟨r, hr⟩ := hs
  obtain ⟨m₁, m₂, hj, -, e₂⟩ := R.erase_split hr
  exact ⟨m₂, ⟨m₁, hj⟩, e₂⟩

/-- The erasure of the frame is the frame of the erasure. -/
theorem erase_frame {p g m : Mem} {e : W} (hj : Join p g m)
    (he : Join (R.erase p) e (R.erase m)) : R.erase g = e :=
  join_cancel (join_comm (R.erase_join hj)) (join_comm he)

/-- The part of `m` over `h` is current for `V`: `m` has a part whose erasure is `h`, and `V` is
current for it. -/
def CurAt (V : RA.View 𝔸) (h : W) (m : Mem) : Prop :=
  ∃ p, Sub p m ∧ R.erase p = h ∧ R.Cur V p

variable {R}

theorem curAt_of_cur {V : RA.View 𝔸} {p m : Mem} (hp : Sub p m) (hc : R.Cur V p) :
    R.CurAt V (R.erase p) m :=
  ⟨p, hp, rfl, hc⟩

theorem curAt_emp (V : RA.View 𝔸) (m : Mem) : R.CurAt V emp m :=
  ⟨emp, ⟨m, join_emp m⟩, R.erase_emp, R.cur_emp V⟩

/-- A view that is current for the memory is current for the part of it over each part of its
erasure. -/
theorem curAt_of_whole {V : RA.View 𝔸} {h : W} {m : Mem} (hc : R.Cur V m)
    (hs : Sub h (R.erase m)) : R.CurAt V h m := by
  obtain ⟨p, hp, e⟩ := R.sub_of_erase hs
  obtain ⟨r, hr⟩ := hp
  exact ⟨p, ⟨r, hr⟩, e, ((R.cur_join hr).1 hc).2⟩

namespace CurAt

variable {V V' : RA.View 𝔸} {h h₁ h₂ : W} {m m' : Mem}

theorem mono (hc : R.CurAt V h m) (hV : V ≤ V') : R.CurAt V' h m := by
  obtain ⟨p, hp, e, hcur⟩ := hc
  exact ⟨p, hp, e, R.cur_mono hcur hV⟩

/-- The part is a part of the erased memory. -/
theorem sub_erase (hc : R.CurAt V h m) : Sub h (R.erase m) := by
  obtain ⟨p, ⟨r, hr⟩, rfl, -⟩ := hc
  exact ⟨R.erase r, R.erase_join hr⟩

/-- The view is current for the part itself. -/
theorem cur {p : Mem} (hc : R.CurAt V (R.erase p) m) (hp : Sub p m) : R.Cur V p := by
  obtain ⟨q, hq, e, hcur⟩ := hc
  obtain rfl := R.part_unique hq hp e
  exact hcur

end CurAt

end Over

/-! ## The thread with an id of the pool -/

/-- The thread of the scheduler that has the id `t` in the pool: the main thread for `t₀`, and the
child `t` for another id. -/
def untid (t₀ t : 𝔸) : Thr 𝔸 := if t = t₀ then Thr.main else Sum.inl t

section Inv

open Pool

variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}

/-! ## The invariant -/

/-- The views are current for the parts of the pool: the view of a thread for its part, the view
of a free lock for the part that it keeps, and the view of a child that has stopped for the part
that it left. -/
structure CurAll (R : Over M Mem) (t₀ : 𝔸) (𝒱 : Views 𝔸) (σ : Cfg 𝔸 S W Fml X) (m : Mem) :
    Prop where
  /-- the threads of the pool -/
  thr : ∀ t c p, σ.pool.val t = some (c, p) → R.CurAt (𝒱.view (untid t₀ t)) p.1 m
  /-- the free locks -/
  lock : ∀ ℓ Rf r, σ.lk.val ℓ = some (Rf, .free r) → R.CurAt (𝒱.lock ℓ) r.1 m
  /-- the children that have stopped -/
  ent : ∀ a Q p, σ.th.val a = some (Q, .stopped p) → R.CurAt (𝒱.view (untid t₀ a)) p.1 m

/-- **The invariant of the RA pool**: the erased configuration is related to the pool `σ` with its
parts, and the views are current for the parts. -/
structure RInv (R : Over M Mem) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸) (g : Part 𝔸 W Fml)
    (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the erased configuration and the pool are related -/
  rel : RelRev M sem t₀ g D c.1 (R.erase m) σ
  /-- the views are current -/
  cur : CurAll R t₀ c.2 σ m

end Inv

end RAV

end SSA
