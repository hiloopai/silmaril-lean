module

public import Silmaril.SSA.Krishnaswami9BA.RA.Can.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRAEndRuns.RA.Can

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Can.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Project a fresh base step onto the acting thread and retain the other slots. -/
theorem step_base_parts {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧
      ∃ e : Part 𝔸 W Fml, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z ∧
        ∀ (B : Finset 𝔸) (b : S.Ret k) (w' : W), M.ActStep ⟨k, v⟩ z.1 B b w' → Disjoint B D →
          ∃ h' : W, Join h' e.1 w' ∧
            Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
            FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  proof_step_base_parts hF ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Split off the child and add its handle to the parent at the given fresh name. -/
theorem step_fork_parts {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp pp' : Part 𝔸 W Fml, Join pc pp p ∧ Join pp (hdl W a Qf) pp' ∧
      Step M sem σ g t {a} {a}
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Qf, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Qf) :=
  proof_step_fork_parts hF ht hs hap hao hath haz

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Trade the handle for the part left by the stopped thread. -/
theorem step_join_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (hdl W a Qa) p ∧ Join p₀ pq p' ∧
      Step M sem σ g t ∅ (supp pq)
        ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_step_join_parts hF ht hs hth

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Account for the handle when detaching the child. -/
theorem step_detach_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .detach, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Join p' (hdl W a Qa) p ∧ Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_step_detach_parts hF ht hs hth

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Construct the lock-table step at a fresh name. -/
theorem step_newlock_parts {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .newlock, R⟩ κ) p o)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p₀ p' : Part 𝔸 W Fml, Join r p₀ p ∧ Join p₀ (cell W ℓ (LCell.full false R)) p' ∧
      Step M sem σ g t {ℓ} {ℓ}
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  proof_step_newlock_parts hF ht hs hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Move the part of a free lock to the acquiring thread. -/
theorem step_acquire_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ (cl : LCell Fml) (p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧
      Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧ Join p₁ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  proof_step_acquire_parts hF ht hs hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Split off the released part for the lock. -/
theorem step_release_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .release, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ (cl : LCell Fml) (r p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧ Join r p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧
      Step M sem σ g t ∅ ∅
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  proof_step_release_parts hF ht hs hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Recover the part of the destroyed free lock. -/
theorem step_destroy_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (cell W ℓ (LCell.full false R)) p ∧ Join p₀ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  proof_step_destroy_parts hF ht hs hl

/-- Thread safety excludes an immediate fault. -/
theorem not_thrFault_of_safeD {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {o : Option Fml} (hs : M.SafeDRev sem Q Sp D c p)
    (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) : ¬ ThrFault M sem D c p o :=
  proof_not_thrFault_of_safeD hs hns

/-- Recover `can_base_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_base_parts
    {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧
      ∃ e : Part 𝔸 W Fml, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z ∧
        ∀ (B : Finset 𝔸) (b : S.Ret k) (w' : W), M.ActStep ⟨k, v⟩ z.1 B b w' → Disjoint B D →
          ∃ h' : W, Join h' e.1 w' ∧
            Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
            FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  step_base_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e)

/-- Recover `can_fork_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_fork_parts
    {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp pp' : Part 𝔸 W Fml, Join pc pp p ∧ Join pp (hdl W a Qf) pp' ∧
      Step M sem σ g t {a} {a}
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Qf, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Qf) :=
  step_fork_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hap hao hath haz

/-- Recover `can_join_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_join_parts
    {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .join, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (hdl W a Qa) p ∧ Join p₀ pq p' ∧
      Step M sem σ g t ∅ (supp pq)
        ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  step_join_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hth

/-- Recover `can_detach_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_detach_parts
    {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .detach, a⟩ κ) p)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Join p' (hdl W a Qa) p ∧ Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  step_detach_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hth

/-- Recover `can_newlock_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_newlock_parts
    {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p₀ p' : Part 𝔸 W Fml, Join r p₀ p ∧ Join p₀ (cell W ℓ (LCell.full false R)) p' ∧
      Step M sem σ g t {ℓ} {ℓ}
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  step_newlock_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hl

/-- Recover `can_acquire_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_acquire_parts
    {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ (cl : LCell Fml) (p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧
      Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧ Join p₁ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  step_acquire_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hl

/-- Recover `can_release_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_release_parts
    {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .release, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ (cl : LCell Fml) (r p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧ Join r p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧
      Step M sem σ g t ∅ ∅
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  step_release_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hl

/-- Recover `can_destroy_parts` from the immediate fault test. -/
theorem _root_.SSA.Vccc6d3b1.SC.Pool.can_destroy_parts
    {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (cell W ℓ (LCell.full false R)) p ∧ Join p₀ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  step_destroy_parts hF ht (not_thrFault_of_safeD (o := none) hs fun _ e => by cases Tree.node_act_inj e) hl

end SC.Pool

end SSA
