module

public import Silmaril.SSA.KrishnaswamiDec16.RA.CurStep.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Can.lean` and
`lean/SSA/SC/Thread/PoolFault.lean`. Adapt his product proofs to
local fault exclusion at just the selected node. Keep the intermediate
joins as well as the SC step. They are needed by `CurAll` when views move.
-/

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  {sem : Fml → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}

theorem others {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) :
    ∃ E, BigJoin (σ.part g) (σ.slots.erase (.thr t)) E ∧ Join p E z := by
  obtain ⟨E, hE, hpE⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hpE
  exact ⟨E, hE, hpE⟩

variable [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {D : Finset 𝔸} {o : Option Fml}

theorem fork_parts {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp pp' : Part 𝔸 W Fml, Join pc pp p ∧ Join pp (hdl W a Qf) pp' ∧
      Step M sem σ g t {a} {a}
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Qf, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Qf) := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨hP, pc, pp, hpc, hsplit⟩ := not_thrFault_fork hs
  have hz : a ∉ z.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.hdls, hath]; rfl)
  obtain ⟨E', -, hpp⟩ := join_assoc (join_comm hsplit) hpE
  obtain ⟨pp', hpp', -⟩ := join_xchg hpp (join_hdl_of_not_mem Qf hz)
  exact ⟨pc, pp, pp', hsplit, hpp',
    Step.fork ht hP hpc hsplit hap hao (TAct.fork a Qf hath hpp') hF.prod haz⟩

theorem join_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (hdl W a Qa) p ∧ Join p₀ pq p' ∧
      Step M sem σ g t ∅ (supp pq)
        ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨Qf, p₀, hj⟩ := not_thrFault_join hs
  have hz : z.2.1.val a = some ⟨Qa⟩ := by rw [hF.agree.hdls, hth]; rfl
  obtain rfl : Qf = Qa := Excl.mk.inj (Option.some.inj
    ((hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have has : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hth)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, has⟩)
  rw [Cfg.part_ent_of hth] at hje
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨p', hp', -⟩ := join_assoc' hy hje
  exact ⟨p₀, p', hj, hp', Step.join ht (TAct.join a Qf pq hj hth hp')⟩

theorem detach_parts {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Qa : Fml} {e : ThrE (Part 𝔸 W Fml)} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .detach, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, e)) :
    ∃ p' : Part 𝔸 W Fml, Join p' (hdl W a Qa) p ∧ Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨Qf, p₀, hj, hQ⟩ := not_thrFault_detach hs
  have hz : z.2.1.val a = some ⟨Qa⟩ := by rw [hF.agree.hdls, hth]; rfl
  obtain rfl : Qf = Qa := Excl.mk.inj (Option.some.inj
    ((hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have he : e.part = emp := by
    cases e with
    | running => rfl
    | stopped pq => exact hQ pq (hF.good.stopped a Qf pq hth)
  exact ⟨p₀, hj, Step.detach ht (TAct.detach a Qf e hj hQ hth he)⟩

theorem newlock_parts {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .newlock, R⟩ κ) p o)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p₀ p' : Part 𝔸 W Fml, Join r p₀ p ∧ Join p₀ (cell W ℓ (LCell.full false R)) p' ∧
      Step M sem σ g t {ℓ} {ℓ}
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨hP, pR, p₀, hpR, hj⟩ := not_thrFault_newlock hs
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.cells, hl]; rfl)
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p', hp', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  exact ⟨pR, p₀, p', hj, hp', Step.newlock ht (TAct.newlock ℓ R pR hP hl hpR hj hp')⟩

theorem acquire_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ (cl : LCell Fml) (p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧
      Join p₀ (cell W ℓ (cl.setHeld true)) p₁ ∧ Join p₁ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨cl, p₀, hh, hj⟩ := not_thrFault_acquire hs
  have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : cl.fml = R :=
    (cell_sub_full ((Sub.of_join_right hj).trans (Sub.of_join_left hpE)) hz).1
  have hls : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hls⟩)
  rw [Cfg.part_lock_of hl] at hje
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain ⟨p₁, hp₁, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
  obtain ⟨p', hp', -⟩ := join_assoc' hyE hje
  exact ⟨cl, p₀, p₁, p', hj, hp₁, hp', Step.acquire ht (TAct.acquire ℓ cl r hh hj hl hp₁ hp')⟩

theorem release_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .release, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .held)) :
    ∃ (cl : LCell Fml) (r p₀ p₁ p' : Part 𝔸 W Fml), Join p₀ (cell W ℓ cl) p ∧ Join r p₁ p₀ ∧
      Join p₁ (cell W ℓ (cl.setHeld false)) p' ∧
      Step M sem σ g t ∅ ∅
        ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨cl, p₀, pR, p₁, hh, hj, hpR, hj₀⟩ := not_thrFault_release hs
  have hz : z.2.2.1.val ℓ = some (LCell.full true R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : cl.fml = R :=
    (cell_sub_full ((Sub.of_join_right hj).trans (Sub.of_join_left hpE)) hz).1
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
  obtain ⟨E', -, hp₁⟩ := join_assoc (join_comm hj₀) hx
  obtain ⟨p', hp', -⟩ := join_xchg hp₁ (cell_flip hxc hz (Or.inl hh) false)
  exact ⟨cl, pR, p₀, p₁, p', hj, hj₀, hp',
    Step.release ht (TAct.release ℓ cl pR hh hj hl hpR hj₀ hp')⟩

theorem destroy_parts {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p₀ p' : Part 𝔸 W Fml, Join p₀ (cell W ℓ (LCell.full false R)) p ∧ Join p₀ r p' ∧
      Step M sem σ g t ∅ (supp r)
        ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') := by
  obtain ⟨E, hE, hpE⟩ := others hF ht
  obtain ⟨Rf, p₀, hj⟩ := not_thrFault_destroy hs
  have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
  obtain rfl : Rf = R := congrArg LCell.fml (Option.some.inj
    ((cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))).symm.trans hz))
  have hls : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hls⟩)
  rw [Cfg.part_lock_of hl] at hje
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE
  obtain ⟨p', hp', -⟩ := join_assoc' hy hje
  exact ⟨p₀, p', hj, hp', Step.destroy ht (TAct.destroy ℓ Rf r hj hl hp')⟩

end SSA.Refinement.ClosedOver.Proofs
