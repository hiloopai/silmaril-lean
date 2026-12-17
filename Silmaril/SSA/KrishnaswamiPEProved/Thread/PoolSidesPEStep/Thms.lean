module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepB.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStep.Actions
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStep.Stops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStep.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
  {g z z' : Part 𝔸 W Fml} {t : 𝔸}

theorem supp_fst_sub (x : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) x.1 ⊆ supp x :=
  proof_supp_fst_sub x

theorem eq_of_same {P P₁ : Finset 𝔸} {ch : 𝔸 → Prop} (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ ch y)
    (h : ∀ y, ¬ ch y) : P₁ = P :=
  proof_eq_of_same hP h

/-- The part of a thread, with another state of the model. -/
theorem ptok_snd {p : Part 𝔸 W Fml} {h' : W} {PL PT : Finset 𝔸} (hp : PTokOk π u PL PT p) :
    PTokOk π u PL PT (h', p.2) :=
  proof_ptok_snd hp

/-- **An action of the model.** -/
theorem base_case (hP : PEHyp M sem own) (hN : PENames π u u' D σ g)
    (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p e z₀ : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' h' : W}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) (hj : Join p e z₀)
    (hst : M.ActStep ⟨k, v⟩ z₀.1 B b w') (hj' : Join h' e.1 w')
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hsafe : SafeActs M σ) (hu'B : u' ∉ B)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (σ.setThr t (κ b) (h', p.2)).lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (σ.setThr t (κ b) (h', p.2)).th.val a ≠ σ.th.val a)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ (σ.setThr t (κ b) (h', p.2)) g ∧
      ∃ N', Step M sem (mixCfg π PL PT σ) (π • g) t B N'
          (mixCfg π PL₁ PT₁ (σ.setThr t (κ b) (h', p.2))) ∧
        N' ⊆ D ∪ (supp (𝔸 := 𝔸) z₀.1 ∪ supp (𝔸 := 𝔸) (b, w')) ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} :=
  proof_base_case hP hN hI hf hpool he hj hst hj' hB hsafe hu'B hPL hPT hf' hz'

/-- **A `fork`.** -/
theorem fork_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z) {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pc pp pp' z₀ : Part 𝔸 W Fml} {a : 𝔸} {T' : Tbl 𝔸 W Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) (hpre : Precise sem P)
    (hpc : pc ∈ sem P) (hj : Join pc pp p) (ha1 : a ∉ σ.pool.dom) (ha2 : a ∉ σ.out.dom)
    (hT : TAct sem σ.toTbl pp (.fork a Q) T' pp') (hz0 : BigJoin (σ.part g) σ.slots z₀)
    (ha3 : a ∉ z₀.2.2.2.dom)
    (hB : Disjoint {a} (D ∪ supp (𝔸 := 𝔸) z.1)) (hu'B : u' ∉ ({a} : Finset 𝔸))
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ b, b ∈ PT₁ ↔ b ∈ PT ∨ T'.th.val b ≠ σ.th.val b)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
        (κ (Sum.inl a)) pp').setTok a Q) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t {a} {a}
        (mixCfg π PL₁ PT₁ ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
          (κ (Sum.inl a)) pp').setTok a Q)) :=
  proof_fork_case hN hI hf hpool hpre hpc hj ha1 ha2 hT hz0 ha3 hB hu'B hPL hPT hf' hz'

/-- **A `stop` of a thread with an entry.** -/
theorem stop_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ.tok.val t = some Q) (hth : σ.th.val t = some (Q, .running)) (hpQ : p ∈ sem Q)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (σ.toTbl.thIns t (Q, .stopped p)).lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (σ.toTbl.thIns t (Q, .stopped p)).th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁
        (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁
          (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t)) :=
  proof_stop_case hN hI hf hpool htk hth hpQ hPL hPT

/-- **A `stop` of a thread with no entry.** -/
theorem stopRest_case (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (hf : FitsAt sem σ g z)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r' : Part 𝔸 W Fml} {Q : Fml}
    (hpool : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htk : σ.tok.val t = some Q) (hpQ : p ∈ sem Q) (hth : σ.th.val t = none)
    (hjr : Join p σ.rest r')
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ.th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁ (((σ.dropThr t).setRest r').dropTok t) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁ (((σ.dropThr t).setRest r').dropTok t)) :=
  proof_stopRest_case hN hI hf hpool htk hpQ hth hjr hPL hPT

/-- **A `ret`.** -/
theorem ret_case (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) {x : X}
    {p : Part 𝔸 W Fml} (hpool : σ.pool.val t = some (Tree.ret x, p))
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ.th.val a ≠ σ.th.val a) :
    PEInv π u u' PL₁ PT₁ ((σ.dropThr t).putOut t x p) g ∧
      Step M sem (mixCfg π PL PT σ) (π • g) t ∅ ∅
        (mixCfg π PL₁ PT₁ ((σ.dropThr t).putOut t x p)) :=
  proof_ret_case hI hf hpool hPL hPT

end PEStep

open PEStep in
/-- **A step of the pool is a step of the pool beside the renamed environment**, and the invariant
of the tokens is kept. -/
theorem PEInv.step (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸}
    {D PL PT PL₁ PT₁ : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hs : Step M sem σ g t B N σ₁) (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hsafe : SafeActs M σ) (hu'B : u' ∉ B)
    (hσ₁ : Supports (↑(D ∪ N ∪ supp (𝔸 := 𝔸) z.1) : Set 𝔸) σ₁)
    (hu'₁ : u' ∉ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hfL : ∀ ℓ, ℓ ∉ PL → σ₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a, a ∉ PT → σ₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') (hz' : supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'}) :
    PEInv π u u' PL₁ PT₁ σ₁ g ∧
      ∃ N', Step M sem (mixCfg π PL PT σ) (π • g) t B N' (mixCfg π PL₁ PT₁ σ₁) ∧
        N' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∪ {u'} :=
  PEInv.proof_step hP hN hI hf hs hB hsafe hu'B hσ₁ hu'₁ hPL hPT hfL hfT hf' hz'

end SSA.V2d0080c6.SC.Pool
