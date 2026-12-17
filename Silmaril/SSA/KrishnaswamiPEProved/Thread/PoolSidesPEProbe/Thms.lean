module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEProbe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEProbe.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEProbe

/-- A part that joins the part `G` of a slot can be joined with the part `r` of another slot. -/
theorem join_other {L : Type*} [SepAlg L] {q k G E z r e : L} (hj : Join q k G) (hG : Join G E z)
    (hr : Join r e E) : ∃ y, Join q r y :=
  proof_join_other hj hG hr

/-- A name of a token of `g` is fixed by `π`. -/
theorem fix_name {π : FinPerm 𝔸} {u u' : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} (hN : PENames π u u' D σ g) {a : 𝔸} (hau : a ≠ u)
    (ha : a ∈ supp (𝔸 := 𝔸) g) : π a = a :=
  proof_fix_name hN hau ha

/-- The slot of the environment is `ETokOk`. -/
theorem env_ok {π : FinPerm 𝔸} {u u' : 𝔸} {PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} (hI : PEInv π u u' PL PT σ g) : ETokOk π PL PT g :=
  proof_env_ok hI

/-- The cell of a part that joins a cell. -/
theorem cell_of_join {p₀ g : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) g) : ∃ c, g.2.2.1.val ℓ = some c ∧ c.fml = cl.fml :=
  proof_cell_of_join hj

/-- The handle of a part that joins a handle. -/
theorem hdl_of_join {p₀ g : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hj : Join p₀ (hdl W a Q) g) : g.2.1.val a = some ⟨Q⟩ :=
  proof_hdl_of_join hj

theorem mem_supp_cell {g : Part 𝔸 W Fml} {ℓ : 𝔸} {c : LCell Fml} (h : g.2.2.1.val ℓ = some c) :
    ℓ ∈ supp (𝔸 := 𝔸) g :=
  proof_mem_supp_cell h

theorem mem_supp_hdl {g : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (h : g.2.1.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) g :=
  proof_mem_supp_hdl h

theorem lcell_fix {π : FinPerm 𝔸} {cl : LCell Fml} (h : π • cl.fml = cl.fml) : π • cl = cl :=
  proof_lcell_fix h

/-- The part of a lock of the mixed pool, in its whole beside the part of the environment. -/
theorem lock_in {σ' : Cfg 𝔸 S W Fml X} {G z : Part 𝔸 W Fml} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hz : BigJoin (σ'.part G) σ'.slots z)
    (hl : σ'.lk.val ℓ = some e) : ∃ E e', Join G E z ∧ Join e.2.part e' E :=
  proof_lock_in hz hl

/-- The part of a thread entry of the mixed pool, in its whole beside the part of the
environment. -/
theorem ent_in {σ' : Cfg 𝔸 S W Fml X} {G z : Part 𝔸 W Fml} {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hz : BigJoin (σ'.part G) σ'.slots z)
    (hl : σ'.th.val a = some e) : ∃ E e', Join G E z ∧ Join e.2.part e' E :=
  proof_ent_in hz hl

/-- A node of the environment, done beside the mixed pool: a move, and the pool fits after. -/
theorem node_move {σ' : Cfg 𝔸 S W Fml X} {G z G' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (h : TAct sem σ'.toTbl G l T' G') (hl : l.plain) (hn : l.new = ∅)
    (hF : FitsAt sem σ' G z) :
    ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
      Move sem σ' G (.node l) σ₂' g₂' ∧ Fits sem σ₂' g₂' :=
  proof_node_move h hl hn hF

end PEProbe

open PEProbe in
/-- **A move that takes from the side of the pool is a move, with the same label, of the mixed pool
beside the renamed part of the environment.** -/
theorem PEInv.probe (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸}
    {σ σ₂ : Cfg 𝔸 S W Fml X} {g g₂ z z' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z')
    (hm : Move sem σ g l σ₂ g₂) (hf₂ : Fits sem σ₂ g₂) (hT : TakesPool PL PT l) :
    ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
      Move sem (mixCfg π PL PT σ) (π • g) l σ₂' g₂' ∧ Fits sem σ₂' g₂' :=
  PEInv.proof_probe hP hN hI hf hf' hm hf₂ hT

end SSA.V2d0080c6.SC.Pool
