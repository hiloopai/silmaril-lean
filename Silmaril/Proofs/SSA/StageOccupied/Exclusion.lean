module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Take.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/-! Independent extension of Neel Krishnaswami's *ssa-v2* §4.15, clause (I4).
    A raw chain consults the tokens and the table. To replay it with
    a different heap, that heap must join with the heaps in the table. -/

public section
universe u
namespace SSA.Pool.StageOccupied.Proofs
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open SSA.V79f482db.SC.Pool (IsTake)
open SSA.V96c4f21a.SC.Pool (NoExp)
open SSA.Ve2a996fe.SC.Pool (LzSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}

private theorem commonPart {i : Slot 𝔸} (hi : i ≠ .env) (g g' : Part 𝔸 W Fml) :
    σ.part g i = σ.part g' i := by
  rw [Cfg.part_env σ g' g, Function.update_of_ne hi]

private theorem oldProduct {gs e e' p : Part 𝔸 W Fml} {f : W}
    (fits : Fits sem σ gs) (fr : Join e.1 f gs.1) (tok : e'.2 = e.2)
    (prod : BigJoin (σ.part e') (σ.slots.filter fun i => slotOwn i) p) :
    ∃ h, BigJoin (σ.part e) (σ.slots.filter fun i => slotOwn i) (h, p.2) ∧ Compatible σ h := by
  let U := σ.slots.filter fun i => slotOwn i
  have env : Slot.env ∈ U := Finset.mem_filter.mpr ⟨Cfg.env_mem_slots, rfl⟩
  have all : U ∪ stock σ = σ.slots := by
    ext i
    simp only [U, stock, Finset.mem_union, Finset.mem_filter]
    cases slotOwn i <;> simp
  have dis : Disjoint U (stock σ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Bool.noConfusion ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨z, fit⟩ := fits
  have whole := fit.prod
  rw [← all] at whole
  obtain ⟨a, b, round, tbl, total⟩ := whole.split dis
  obtain ⟨u, common, ju⟩ := round.take env
  obtain ⟨v, rest, jv⟩ := prod.take env
  have eq : v = u := (rest.congr fun i hi => commonPart (Finset.mem_erase.mp hi).1 _ _).func common
  subst v
  obtain ⟨h, mk, jf⟩ := join_assoc (join_comm fr) ju.1
  obtain ⟨q, jt, _⟩ := join_assoc jf total.1
  refine ⟨h, ?_, b.1, q, ?_, jt⟩
  · have tokens : Join e.2 u.2 p.2 := tok ▸ jv.2
    rw [Cfg.part_env σ gs e]
    exact BigJoin.replace env common ⟨mk, tokens⟩
  · apply (bigJoin_fst tbl).congr
    intro i hi
    have ne : i ≠ .env := fun eq => Finset.disjoint_left.mp dis env (eq ▸ hi)
    exact congrArg Prod.fst (commonPart ne _ _)

/-- Transport Krishnaswami's actual (I4) with no fit premise at the
target. The liberal heap at the source is a subheap of the shown part. -/
theorem noExp_heap {Q Y : Type u} {x y : LzSt 𝔸 S W Fml Y Q}
    {gs e e' : Part 𝔸 W Fml} {f : W}
    (old : NoExp sem σ e x) (fit : Fits sem σ gs) (fr : Join e.1 f gs.1)
    (tok : e'.2 = e.2) (locks : y.pool.lk = x.pool.lk) (priv : y.priv = x.priv) :
    NoExp sem σ e' y := by
  intro p p' cfg prod tail k mem free
  obtain ⟨h, initial, compat⟩ := oldProduct fit fr tok prod
  obtain ⟨h', steps, _⟩ := replay tail compat
  rw [locks, priv] at mem
  rw [locks] at free
  exact old _ _ cfg initial steps k mem free

end SSA.Pool.StageOccupied.Proofs
