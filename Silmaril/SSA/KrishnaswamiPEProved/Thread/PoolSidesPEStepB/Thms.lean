module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepA.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStepB.lean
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

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
  {g z : Part 𝔸 W Fml} {t : 𝔸}

theorem thr_ptok (hI : PEInv π u u' PL PT σ g) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hpool : σ.pool.val t = some (c, p)) : PTokOk π u PL PT p :=
  proof_thr_ptok hI hpool

theorem tok_fix (hI : PEInv π u u' PL PT σ g) {Q : Fml} (htk : σ.tok.val t = some Q)
    (ht : t ∉ PT) : t ≠ u ∧ π • Q = Q :=
  proof_tok_fix hI htk ht

theorem fix_of (hN : PENames π u u' D σ g) {y : 𝔸} (h1 : y ≠ u) (h2 : y ≠ u') : π y = y :=
  proof_fix_of hN h1 h2

theorem mem_supp_of_cell {p : Part 𝔸 W Fml} {y : 𝔸} {c : LCell Fml}
    (h : p.2.2.1.val y = some c) : y ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_of_cell h

theorem mem_supp_of_hdl {p : Part 𝔸 W Fml} {y : 𝔸} {Q : Excl Fml}
    (h : p.2.1.val y = some Q) : y ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_of_hdl h

/-- The lock that a node of a thread changes. -/
theorem touch_ok_lk (hN : PENames π u u' D σ g) (huL : u ∉ PL) {p : Part 𝔸 W Fml}
    (hp : PTokOk π u PL PT p) (hpD : supp (𝔸 := 𝔸) p ⊆ D) {B : Finset 𝔸} (hBD : Disjoint B D)
    (hu'B : u' ∉ B) {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (hy : (∃ c : LCell Fml, p.2.2.1.val y = some c ∧ ∀ e, T.lk.val y = some e → e.1 = c.fml) ∨
      (T.lk.val y = none ∧ y ∈ B)) :
    y ≠ u ∧ y ≠ u' ∧ (y ∉ PL → ∀ e, T.lk.val y = some e → π • e.1 = e.1) :=
  proof_touch_ok_lk hN huL hp hpD hBD hu'B hy

/-- The thread entry that a node of a thread changes. -/
theorem touch_ok_th (hN : PENames π u u' D σ g) (huT : u ∉ PT) {p : Part 𝔸 W Fml}
    (hp : PTokOk π u PL PT p) (hpD : supp (𝔸 := 𝔸) p ⊆ D) {B : Finset 𝔸} (hBD : Disjoint B D)
    (hu'B : u' ∉ B) {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (hy : (∃ Q : Excl Fml, p.2.1.val y = some Q ∧ ∀ e, T.th.val y = some e → e.1 = Q.val) ∨
      (T.th.val y = none ∧ y ∈ B)) :
    y ≠ u ∧ y ≠ u' ∧ (y ∉ PT → ∀ e, T.th.val y = some e → π • e.1 = e.1) :=
  proof_touch_ok_th hN huT hp hpD hBD hu'B hy

theorem lk_part_supp {T : Tbl 𝔸 W Fml} {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (hT : Supports (↑D : Set 𝔸) T) (he : T.lk.val ℓ = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ D :=
  proof_lk_part_supp hT he

theorem th_part_supp {T : Tbl 𝔸 W Fml} {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hT : Supports (↑D : Set 𝔸) T) (he : T.th.val a = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ D :=
  proof_th_part_supp hT he

/-- The part that an entry kept, if the step changes it: `PTokOk`. -/
theorem old_lk (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hL : PL ⊆ PL₁)
    (hT : PT ⊆ PT₁) {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (hfix : ℓ ∉ PL → π • e.2.part = e.2.part) (he : σ.lk.val ℓ = some e) :
    PTokOk π u PL₁ PT₁ e.2.part :=
  proof_old_lk hN hI hL hT hfix he

theorem old_th (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hL : PL ⊆ PL₁)
    (hT : PT ⊆ PT₁) {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hfix : a ∉ PT → π • e.2.part = e.2.part) (he : σ.th.val a = some e) :
    PTokOk π u PL₁ PT₁ e.2.part :=
  proof_old_th hN hI hL hT hfix he

theorem lkE_fix {e : Fml × LockE (Part 𝔸 W Fml)} (h1 : π • e.1 = e.1)
    (h2 : π • e.2.part = e.2.part) : π • e = e :=
  proof_lkE_fix h1 h2

theorem thE_fix {e : Fml × ThrE (Part 𝔸 W Fml)} (h1 : π • e.1 = e.1)
    (h2 : π • e.2.part = e.2.part) : π • e = e :=
  proof_thE_fix h1 h2

/-- **A node of the table that is not a `fork` or a `stop`.** -/
theorem tact_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z) {c₀ c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {B : Finset 𝔸}
    (hpool : σ.pool.val t = some (c₀, p)) (hT : TAct sem σ.toTbl p l T' p')
    (hnf : ∀ a Q, l ≠ .fork a Q) (hns : ∀ a pq, l ≠ .stop a pq)
    (hmade : ∀ y R r, l = .newlock y R r → y ∈ B) (hBD : Disjoint B D) (hu'B : u' ∉ B)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ σ.th.val a)
    (hfL : ∀ ℓ, ℓ ∉ PL → T'.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a, a ∉ PT → T'.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part) :
    PEInv π u u' PL₁ PT₁ ((σ.withTbl T').setThr t c p') g ∧
      TAct sem (mixTbl π PL PT σ.toTbl) p l (mixTbl π PL₁ PT₁ T') p' :=
  proof_tact_case hN hI hf hpool hT hnf hns hmade hBD hu'B hPL hPT hfL hfT

end PEStep

end SSA.V2d0080c6.SC.Pool
