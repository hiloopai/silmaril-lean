module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms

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

theorem proof_join_other {L : Type*} [SepAlg L] {q k G E z r e : L} (hj : Join q k G) (hG : Join G E z)
    (hr : Join r e E) : ∃ y, Join q r y := by
  obtain ⟨x, hx, -⟩ := join_xchg hj hG
  obtain ⟨y, hy, -⟩ := join_assoc' hx hr
  exact ⟨y, hy⟩

theorem proof_fix_name {π : FinPerm 𝔸} {u u' : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} (hN : PENames π u u' D σ g) {a : 𝔸} (hau : a ≠ u)
    (ha : a ∈ supp (𝔸 := 𝔸) g) : π a = a := by
  have hau' : a ≠ u' := fun e => hN.u'D (e ▸ hN.env ha)
  rw [hN.perm]
  exact FinPerm.swap_apply_of_ne_of_ne hau hau'

theorem proof_env_ok
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {u u' : 𝔸} {PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} (hI : PEInv π u u' PL PT σ g) : ETokOk π PL PT g :=
  hI.env .env Cfg.env_mem_slots (fun h => h)

theorem proof_cell_of_join {p₀ g : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) g) : ∃ c, g.2.2.1.val ℓ = some c ∧ c.fml = cl.fml := by
  obtain ⟨-, -, j2, -⟩ := part_join_iff.1 (join_comm hj)
  exact cell_join_left j2 (FMap.val_single_self ℓ cl)

theorem proof_hdl_of_join {p₀ g : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hj : Join p₀ (hdl W a Q) g) : g.2.1.val a = some ⟨Q⟩ := by
  obtain ⟨-, j1, -, -⟩ := part_join_iff.1 (join_comm hj)
  exact excl_join_left j1 (FMap.val_single_self a _)

theorem proof_mem_supp_cell {g : Part 𝔸 W Fml} {ℓ : 𝔸} {c : LCell Fml} (h : g.2.2.1.val ℓ = some c) :
    ℓ ∈ supp (𝔸 := 𝔸) g :=
  (supp_tok_sub g).2.1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some h)))

theorem proof_mem_supp_hdl {g : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (h : g.2.1.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) g :=
  (supp_tok_sub g).1 (FMap.mem_supp.2 (Or.inl (FMap.mem_dom_of_eq_some h)))

theorem proof_lcell_fix
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {Fml : Type u} [Nominal 𝔸 Fml]
    {π : FinPerm 𝔸} {cl : LCell Fml} (h : π • cl.fml = cl.fml) : π • cl = cl := by
  obtain ⟨q, s, f, hp, hl⟩ := cl
  show (⟨q, s, π • f, hp, hl⟩ : LCell Fml) = ⟨q, s, f, hp, hl⟩
  simp only at h
  rw [h]

theorem proof_lock_in
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ' : Cfg 𝔸 S W Fml X} {G z : Part 𝔸 W Fml} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hz : BigJoin (σ'.part G) σ'.slots z)
    (hl : σ'.lk.val ℓ = some e) : ∃ E e', Join G E z ∧ Join e.2.part e' E := by
  obtain ⟨E, hE, hGE⟩ := hz.take Cfg.env_mem_slots
  obtain ⟨e', -, hre⟩ := hE.take (Finset.mem_erase.2 ⟨by simp,
    Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)⟩)
  rw [Cfg.part_lock_of hl] at hre
  exact ⟨E, e', hGE, hre⟩

theorem proof_ent_in
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ' : Cfg 𝔸 S W Fml X} {G z : Part 𝔸 W Fml} {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hz : BigJoin (σ'.part G) σ'.slots z)
    (hl : σ'.th.val a = some e) : ∃ E e', Join G E z ∧ Join e.2.part e' E := by
  obtain ⟨E, hE, hGE⟩ := hz.take Cfg.env_mem_slots
  obtain ⟨e', -, hre⟩ := hE.take (Finset.mem_erase.2 ⟨by simp,
    Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hl)⟩)
  rw [Cfg.part_ent_of hl] at hre
  exact ⟨E, e', hGE, hre⟩

theorem proof_node_move
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ' : Cfg 𝔸 S W Fml X} {G z G' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (h : TAct sem σ'.toTbl G l T' G') (hl : l.plain) (hn : l.new = ∅)
    (hF : FitsAt sem σ' G z) :
    ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
      Move sem σ' G (.node l) σ₂' g₂' ∧ Fits sem σ₂' g₂' :=
  ⟨_, _, Move.node (EAct.node hl h) (by rw [hn]; exact Finset.disjoint_empty_left _),
    h.fitsAt_env hl hF⟩

end PEProbe

open PEProbe in
theorem PEInv.proof_probe (_hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸}
    {σ σ₂ : Cfg 𝔸 S W Fml X} {g g₂ z z' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (_hf : FitsAt sem σ g z)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z')
    (hm : Move sem σ g l σ₂ g₂) (hf₂ : Fits sem σ₂ g₂) (hT : TakesPool PL PT l) :
    ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
      Move sem (mixCfg π PL PT σ) (π • g) l σ₂' g₂' ∧ Fits sem σ₂' g₂' := by
  cases l with
  | quiet => exact hT.elim
  | cont t x p o =>
    cases hm with
    | cont ho hp hj =>
      have hoT : (mixCfg π PL PT σ).out.val t = some (x, p) := ho
      obtain ⟨p'', g'', hp'', hg''⟩ := Cfg.cont_exists hf'.prod hoT
      have hp2 : Join p ((mixCfg π PL PT σ).tokPart t) _ := hp
      obtain rfl := join_func hp2 hp''
      refine ⟨_, g'', Move.cont hoT hp2 hg'', z', ?_⟩
      exact ⟨Cfg.bigJoin_cont hf'.prod hoT hp2 hg'', hf'.agree, hf'.good,
        hf'.out.mono_right (Finset.erase_subset _ _)⟩
  | node l =>
    cases l with
    | acquire ℓ r =>
      have hℓ : ℓ ∈ PL := hT
      cases hm with
      | node hE _ => ?_
      cases hE.tact_of_plain trivial with
      | acquire _ cl _ hh hj hl _ _ =>
        obtain ⟨c, hc, hcf⟩ := PEProbe.proof_cell_of_join hj
        have hfx : π • cl.fml = cl.fml := hcf ▸ (proof_env_ok hI).cell ℓ c hc hℓ
        have hπℓ : π ℓ = ℓ := proof_fix_name hN (fun e => hI.uL (e ▸ hℓ)) (proof_mem_supp_cell hc)
        have hjT := NomSepAlg.join_smul π hj
        rw [smul_cell, hπℓ, proof_lcell_fix hfx] at hjT
        have hlT : (mixCfg π PL PT σ).toTbl.lk.val ℓ = some (cl.fml, .free r) := by
          show (mixTbl π PL PT σ.toTbl).lk.val ℓ = _
          simp only [mixTbl_lk, hℓ, ↓reduceIte]
          exact hl
        obtain ⟨E, e, hGE, hre⟩ := proof_lock_in hf'.prod hlT
        have hz : z'.2.2.1.val ℓ = some (LCell.full false cl.fml) := by
          rw [hf'.agree.cells, hlT]; rfl
        obtain ⟨x, hx, hxc⟩ := join_xchg hjT hGE
        obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
        obtain ⟨w, hw, -⟩ := join_assoc' hyE hre
        exact proof_node_move (TAct.acquire ℓ cl r hh hjT hlT hy hw) trivial rfl hf'
    | destroy ℓ r =>
      have hℓ : ℓ ∈ PL := hT
      cases hm with
      | node hE _ => ?_
      cases hE.tact_of_plain trivial with
      | destroy _ R _ hj hl _ =>
        obtain ⟨c, hc, hcf⟩ := PEProbe.proof_cell_of_join hj
        have hfx : π • R = R := by
          have := (proof_env_ok hI).cell ℓ c hc hℓ
          rw [hcf] at this
          exact this
        have hπℓ : π ℓ = ℓ := proof_fix_name hN (fun e => hI.uL (e ▸ hℓ)) (proof_mem_supp_cell hc)
        have hjT := NomSepAlg.join_smul π hj
        rw [smul_cell, hπℓ, proof_lcell_fix (by simpa using hfx)] at hjT
        have hlT : (mixCfg π PL PT σ).toTbl.lk.val ℓ = some (R, .free r) := by
          show (mixTbl π PL PT σ.toTbl).lk.val ℓ = _
          simp only [mixTbl_lk, hℓ, ↓reduceIte]
          exact hl
        obtain ⟨E, e, hGE, hre⟩ := proof_lock_in hf'.prod hlT
        obtain ⟨w, hw⟩ := proof_join_other hjT hGE hre
        exact proof_node_move (TAct.destroy ℓ R r hjT hlT hw) trivial rfl hf'
    | join a pq =>
      have ha : a ∈ PT := hT
      cases hm with
      | node hE _ => ?_
      cases hE.tact_of_plain trivial with
      | join _ Q _ hj hl _ =>
        have hc := proof_hdl_of_join hj
        have hfx : π • Q = Q := (proof_env_ok hI).hdl a ⟨Q⟩ hc ha
        have hπa : π a = a := proof_fix_name hN (fun e => hI.uT (e ▸ ha)) (proof_mem_supp_hdl hc)
        have hjT := NomSepAlg.join_smul π hj
        rw [smul_hdl, hπa, hfx] at hjT
        have hlT : (mixCfg π PL PT σ).toTbl.th.val a = some (Q, .stopped pq) := by
          show (mixTbl π PL PT σ.toTbl).th.val a = _
          simp only [mixTbl_th, ha, ↓reduceIte]
          exact hl
        obtain ⟨E, e, hGE, hre⟩ := proof_ent_in hf'.prod hlT
        obtain ⟨w, hw⟩ := proof_join_other hjT hGE hre
        exact proof_node_move (TAct.join a Q pq hjT hlT hw) trivial rfl hf'
    | fork _ _ => exact hT.elim
    | stop _ _ => exact hT.elim
    | detach _ => exact hT.elim
    | newlock _ _ _ => exact hT.elim
    | release _ _ => exact hT.elim

end SSA.V2d0080c6.SC.Pool
