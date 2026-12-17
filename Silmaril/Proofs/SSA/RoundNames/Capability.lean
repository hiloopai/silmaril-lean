module

public import Silmaril.SSA.RoundNames.Access.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {σ : Cfg 𝔸 S W Fml X} {g r : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Every outside share suffices when the lock is free. Agreement
forces both the formula and the held bit, even for a fractional share. -/
theorem can_acquire (fit : Fits sem σ g) (free : σ.lk.val a = some (Q, .free r))
    (share : a ∈ g.2.2.1.dom) :
    ∃ g', TAct sem σ.toTbl g (.acquire a r) (σ.toTbl.lkIns a (Q, .held)) g' := by
  obtain ⟨z, hf⟩ := fit
  obtain ⟨cl, hc⟩ := Option.ne_none_iff_exists'.mp ((g.2.2.1.hdom a).mp share)
  have split := join_cell_erase hc
  obtain ⟨frame, hf', whole⟩ := hf.prod.take Cfg.env_mem_slots
  have slot := Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some free)
  obtain ⟨_, _, payload⟩ := hf'.take (Finset.mem_erase.mpr ⟨by simp, slot⟩)
  rw [Cfg.part_lock_of free] at payload
  have value : z.2.2.1.val a = some (LCell.full false Q) := by
    rw [hf.agree.cells, free]; rfl
  obtain ⟨x, hrem, hcl⟩ := join_xchg split whole
  obtain ⟨tag, held⟩ := cell_sub_fml ⟨x, hcl⟩ value
  change Q = cl.fml at tag
  subst Q
  have off : cl.held = false := Bool.eq_false_iff.mpr (fun on => Bool.noConfusion (held on))
  obtain ⟨_, flipped, joined⟩ := join_xchg hrem (cell_flip hcl value (.inr rfl) true)
  obtain ⟨g', get, _⟩ := join_assoc' joined payload
  exact ⟨g', .acquire a cl r off split free flipped get⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Agreement likewise supplies the exact formula of a stopped thread. -/
theorem can_join (fit : Fits sem σ g) (stopped : σ.th.val a = some (Q, .stopped r))
    (handle : a ∈ g.2.1.dom) :
    ∃ g', TAct sem σ.toTbl g (.join a r) (σ.toTbl.thDel a) g' := by
  obtain ⟨z, hf⟩ := fit
  obtain ⟨⟨R⟩, hc⟩ := Option.ne_none_iff_exists'.mp ((g.2.1.hdom a).mp handle)
  have split := join_hdl_erase hc
  obtain ⟨frame, hf', whole⟩ := hf.prod.take Cfg.env_mem_slots
  have slot := Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some stopped)
  obtain ⟨_, _, payload⟩ := hf'.take (Finset.mem_erase.mpr ⟨by simp, slot⟩)
  rw [Cfg.part_ent_of stopped] at payload
  obtain ⟨x, rem, hdl⟩ := join_xchg split whole
  have value := hdl_sub ⟨x, hdl⟩
  rw [hf.agree.hdls, stopped] at value
  have tag : Q = R := congrArg Excl.val (Option.some.inj value)
  subst R
  obtain ⟨g', get, _⟩ := join_assoc' rem payload
  exact ⟨g', .join a Q r split stopped get⟩

variable {T T' : Tbl 𝔸 W Fml} {g' : Part 𝔸 W Fml}

theorem acquire_requires (h : TAct sem T g (.acquire a r) T' g') : a ∈ g.2.2.1.dom := by
  obtain ⟨_, _, _, _, j, _⟩ := h.acquire_inv
  obtain ⟨_, eq, _⟩ := cell_sub (Sub.of_join_right j)
  exact FMap.mem_dom_of_eq_some eq

/-- Destruction also requires a share, in fact the whole cell. -/
theorem destroy_requires (h : TAct sem T g (.destroy a r) T' g') : a ∈ g.2.2.1.dom := by
  obtain ⟨_, _, j, _⟩ := h.destroy_inv
  exact FMap.mem_dom_of_eq_some (cell_full_sub (Sub.of_join_right j))

/-- At the instant of a deposit the acting part does keep a share. -/
theorem deposit_share (h : TAct sem T g (.release a r) T' g' ∨
    ∃ R, TAct sem T g (.newlock a R r) T' g') : a ∈ g'.2.2.1.dom := by
  rcases h with h | ⟨_, h⟩
  · obtain ⟨_, _, _, _, _, _, _, _, j, _⟩ := h.release_inv
    obtain ⟨_, eq, _⟩ := cell_sub (Sub.of_join_right j)
    exact FMap.mem_dom_of_eq_some eq
  · obtain ⟨_, _, _, _, _, j, _⟩ := h.newlock_inv
    exact FMap.mem_dom_of_eq_some (cell_full_sub (Sub.of_join_right j))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A whole cell in any one slot excludes even fractional shares
in all the others, including all live threads in a forked pool. -/
theorem exclusive_slot (fit : Fits sem σ g) {i j : Slot 𝔸} (hi : i ∈ σ.slots)
    (hj : j ∈ σ.slots) (diff : i ≠ j) {b : Bool}
    (key : Sub (cell W a (LCell.full b Q)) (σ.part g i)) : a ∉ (σ.part g j).2.2.1.dom := by
  intro share
  obtain ⟨cl, eq⟩ := Option.ne_none_iff_exists'.mp (((σ.part g j).2.2.1.hdom a).mp share)
  obtain ⟨_, hz⟩ := fit
  obtain ⟨_, _, _, right, _, left⟩ := BigJoin.take2 hi hj diff hz.prod
  obtain ⟨_, pair, _⟩ := join_assoc' left right
  exact no_cell_of_full key.choose_spec (join_cell_erase eq) pair

end SSA.Pool.RoundNames.Proofs
