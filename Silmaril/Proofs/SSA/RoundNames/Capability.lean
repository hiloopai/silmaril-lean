module

public import Silmaril.SSA.RoundNames.Access.Defs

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

end SSA.Pool.RoundNames.Proofs
