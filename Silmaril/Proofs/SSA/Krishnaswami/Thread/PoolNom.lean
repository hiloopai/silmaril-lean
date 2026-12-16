module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace FMap

variable {𝔸 : Type*} {β : Type*} [MulAction (FinPerm 𝔸) β]

variable {s : Set 𝔸} {m : FMap 𝔸 β} {a : 𝔸} {b : β}

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

theorem proof_dom_subset_of_supports {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) m) : m.dom ⊆ s :=
  fun a ha => by
  by_contra hns
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (m.dom ∪ s)
  rw [Finset.mem_union, not_or] at hc
  have hfix : FinPerm.swap a c • m = m := h _ fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hns (e ▸ Finset.mem_coe.1 hb))
      (fun e => hc.2 (e ▸ Finset.mem_coe.1 hb))
  have hv : (m.val c).map (fun v => FinPerm.swap a c • v) = m.val a := by
    have := congrFun (congrArg val hfix) a
    rw [smul_val, FinPerm.swap_inv, FinPerm.swap_apply_left] at this
    exact this
  rw [val_eq_none hc.1] at hv
  exact (m.hdom a).1 ha hv.symm

theorem proof_supports_val {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) m) (e : m.val a = some b) :
    Supports (↑s : Set 𝔸) b := fun π hπ => by
  have ha : π a = a := hπ a (Finset.mem_coe.2 (proof_dom_subset_of_supports h (mem_dom_of_eq_some e)))
  have h1 := smul_val_of_some π e
  rw [h π hπ, ha, e] at h1
  exact (Option.some.inj h1).symm

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_val_of_smul_val {π : FinPerm 𝔸} {m : FMap 𝔸 β} {a : 𝔸} {b : β}
    (e : (π • m).val a = some b) : m.val (π⁻¹ a) = some (π⁻¹ • b) := by
  rw [smul_val] at e
  cases h : m.val (π⁻¹ a) with
  | none =>
    rw [h] at e
    cases e
  | some b₀ =>
    rw [h] at e
    obtain rfl := Option.some.inj e
    rw [inv_smul_smul]

end FMap

theorem BigJoin.proof_smul {𝔸 : Type*} {L : Type*} [NomSepAlg 𝔸 L] {ι : Type*} [DecidableEq ι]
    (π : FinPerm 𝔸) {f f' : ι → L} {φ : ι → ι} (hφ : Function.Injective φ)
    (hf : ∀ i, f' (φ i) = π • f i) {s : Finset ι} {x : L} (h : BigJoin f s x) :
    BigJoin f' (s.image φ) (π • x) := by
  induction h with
  | empty =>
    rw [Finset.image_empty, NomSepAlg.smul_emp]
    exact BigJoin.empty
  | @insert i s r x hi _ hj ih =>
    rw [Finset.image_insert]
    refine BigJoin.insert (fun hm => ?_) ih ?_
    · obtain ⟨j, hj', e⟩ := Finset.mem_image.1 hm
      exact hi (hφ e ▸ hj')
    · rw [hf]
      exact NomSepAlg.join_smul π hj

section Opt

variable {𝔸 : Type*} {A : Type*} [Nominal 𝔸 A]

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_none : supp (𝔸 := 𝔸) (none : Option A) = ∅ :=
  Finset.subset_empty.1 (supp_subset fun _ _ => rfl)

theorem proof_supp_some (x : A) : supp (𝔸 := 𝔸) (some x) = supp x :=
  Finset.Subset.antisymm (supp_map_subset some (fun _ _ => rfl) x)
    (supp_subset fun π hπ => Option.some.inj (supp_supports (some x) π hπ))

end Opt

namespace Pool

section Tables

variable {𝔸 : Type u} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

theorem Lbl.proof_new_smul (π : FinPerm 𝔸) (l : Lbl 𝔸 W Fml) :
    (π • l).new = l.new.map π.toEmbedding := by
  cases l <;> simp [Lbl.new]

variable {X : Type u}

variable [DecidableEq 𝔸]

theorem Tbl.proof_smul_thIns (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸)
    (e : Fml × ThrE (Part 𝔸 W Fml)) : π • T.thIns a e = (π • T).thIns (π a) (π • e) :=
  congrArg (Tbl.mk (π • T.lk)) (FMap.smul_insert π T.th a e)

theorem Tbl.proof_smul_thDel (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸) :
    π • T.thDel a = (π • T).thDel (π a) :=
  congrArg (Tbl.mk (π • T.lk)) (FMap.smul_erase π T.th a)

theorem Tbl.proof_smul_lkIns (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸)
    (e : Fml × LockE (Part 𝔸 W Fml)) : π • T.lkIns ℓ e = (π • T).lkIns (π ℓ) (π • e) :=
  congrArg (fun m => Tbl.mk m (π • T.th)) (FMap.smul_insert π T.lk ℓ e)

theorem Tbl.proof_smul_lkDel (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) :
    π • T.lkDel ℓ = (π • T).lkDel (π ℓ) :=
  congrArg (fun m => Tbl.mk m (π • T.th)) (FMap.smul_erase π T.lk ℓ)

end Tables

section Cfg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

@[local simp] theorem Cfg.proof_smul_toTbl (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).toTbl = π • σ.toTbl := rfl

@[local simp] theorem Cfg.proof_smul_pool (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).pool = π • σ.pool := rfl

@[local simp] theorem Cfg.proof_smul_tok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).tok = π • σ.tok := rfl

@[local simp] theorem Cfg.proof_smul_out (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).out = π • σ.out := rfl

@[local simp] theorem Cfg.proof_smul_rest (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).rest = π • σ.rest := rfl

theorem Cfg.proof_smul_withTbl (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (T : Tbl 𝔸 W Fml) :
    π • σ.withTbl T = (π • σ).withTbl (π • T) := rfl

theorem Cfg.proof_smul_setThr (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    π • σ.setThr t c p = (π • σ).setThr (π t) (π • c) (π • p) :=
  congrArg (fun m => (⟨π • σ.toTbl, m, π • σ.tok, π • σ.out, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_insert π σ.pool t (c, p))

theorem Cfg.proof_smul_dropThr (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.dropThr t = (π • σ).dropThr (π t) :=
  congrArg (fun m => (⟨π • σ.toTbl, m, π • σ.tok, π • σ.out, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_erase π σ.pool t)

theorem Cfg.proof_smul_setTok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) :
    π • σ.setTok a Q = (π • σ).setTok (π a) (π • Q) :=
  congrArg (fun m => (⟨π • σ.toTbl, π • σ.pool, m, π • σ.out, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_insert π σ.tok a Q)

theorem Cfg.proof_smul_dropTok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    π • σ.dropTok a = (π • σ).dropTok (π a) :=
  congrArg (fun m => (⟨π • σ.toTbl, π • σ.pool, m, π • σ.out, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_erase π σ.tok a)

theorem Cfg.proof_smul_tok_val (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.tok.val t = (π • σ).tok.val (π t) := by
  rw [Cfg.proof_smul_tok, FMap.smul_val, FinPerm.inv_apply_self]
  rfl

theorem Cfg.proof_smul_putOut (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (x : X)
    (p : Part 𝔸 W Fml) : π • σ.putOut t x p = (π • σ).putOut (π t) (π • x) (π • p) :=
  congrArg (fun m => (⟨π • σ.toTbl, π • σ.pool, π • σ.tok, m, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_insert π σ.out t (x, p))

theorem Cfg.proof_smul_dropOut (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.dropOut t = (π • σ).dropOut (π t) :=
  congrArg (fun m => (⟨π • σ.toTbl, π • σ.pool, π • σ.tok, m, π • σ.rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.smul_erase π σ.out t)

theorem Cfg.proof_smul_setRest (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    π • σ.setRest r = (π • σ).setRest (π • r) := rfl

theorem Cfg.proof_mem_slots_smul {π : FinPerm 𝔸} {σ : Cfg 𝔸 S W Fml X} {i : Slot 𝔸} :
    π • i ∈ (π • σ).slots ↔ i ∈ σ.slots := by
  cases i with
  | thr t => simp only [Slot.smul_thr, Cfg.thr_mem_slots, Cfg.proof_smul_pool, FMap.mem_smul_dom]
  | tok t => simp only [Slot.smul_tok, Cfg.tok_mem_slots, Cfg.proof_smul_tok, FMap.mem_smul_dom]
  | lock ℓ =>
    simp only [Slot.smul_lock, Cfg.lock_mem_slots]
    exact FMap.mem_smul_dom
  | ent a =>
    simp only [Slot.smul_ent, Cfg.ent_mem_slots]
    exact FMap.mem_smul_dom
  | out t => simp only [Slot.smul_out, Cfg.out_mem_slots, Cfg.proof_smul_out, FMap.mem_smul_dom]
  | rest => simp
  | env => simp

theorem Cfg.proof_slots_smul (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).slots = σ.slots.image (π • ·) := by
  ext i
  rw [Finset.mem_image]
  constructor
  · intro h
    refine ⟨π⁻¹ • i, ?_, smul_inv_smul π i⟩
    rw [← Cfg.proof_mem_slots_smul (π := π), smul_inv_smul]
    exact h
  · rintro ⟨j, hj, rfl⟩
    exact Cfg.proof_mem_slots_smul.2 hj

variable [Infinite 𝔸]

theorem Cfg.proof_part_smul (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (i : Slot 𝔸) :
    (π • σ).part (π • g) (π • i) = π • σ.part g i := by
  have he : π • (emp : Part 𝔸 W Fml) = emp := NomSepAlg.smul_emp π
  cases i with
  | thr t =>
    show (((π • σ.pool).val (π t)).map Prod.snd).getD emp = π • ((σ.pool.val t).map Prod.snd).getD emp
    rw [FMap.smul_val_apply]
    cases σ.pool.val t with
    | none => exact he.symm
    | some e => rfl
  | tok t =>
    show (((π • σ.tok).val (π t)).map (runTok W (π t))).getD emp =
      π • ((σ.tok.val t).map (runTok W t)).getD emp
    rw [FMap.smul_val_apply]
    cases σ.tok.val t with
    | none => exact he.symm
    | some Q => exact (smul_runTok π t Q).symm
  | lock ℓ =>
    show (((π • σ.lk).val (π ℓ)).map fun e => e.2.part).getD emp
      = π • ((σ.lk.val ℓ).map fun e => e.2.part).getD emp
    rw [FMap.smul_val_apply]
    cases σ.lk.val ℓ with
    | none => exact he.symm
    | some e =>
      obtain ⟨R, e⟩ := e
      cases e with
      | free r => rfl
      | held => exact he.symm
  | ent a =>
    show (((π • σ.th).val (π a)).map fun e => e.2.part).getD emp
      = π • ((σ.th.val a).map fun e => e.2.part).getD emp
    rw [FMap.smul_val_apply]
    cases σ.th.val a with
    | none => exact he.symm
    | some e =>
      obtain ⟨Q, e⟩ := e
      cases e with
      | running => exact he.symm
      | stopped p => rfl
  | out t =>
    show (((π • σ.out).val (π t)).map Prod.snd).getD emp = π • ((σ.out.val t).map Prod.snd).getD emp
    rw [FMap.smul_val_apply]
    cases σ.out.val t with
    | none => exact he.symm
    | some e => rfl
  | rest => rfl
  | env => rfl

theorem Cfg.proof_prod_smul (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (h : BigJoin (σ.part g) s z) :
    BigJoin ((π • σ).part (π • g)) (s.image (π • ·)) (π • z) :=
  h.proof_smul π (MulAction.injective π) fun i => Cfg.proof_part_smul π σ g i

omit [Infinite 𝔸] in
theorem Cfg.proof_pool_smul_node (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {k : (thrSigF 𝔸 Fml S).Kind} {v : (thrSigF 𝔸 Fml S).Arg k}
    {κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨k, v⟩ κ, p)) :
    (π • σ).pool.val (π t)
      = some (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨k, π • v⟩ (fun r => π • κ (π⁻¹ • r)), π • p) :=
  (FMap.smul_val_of_some π ht).trans
    (congrArg (fun c => some (c, π • p)) (Tree.smul_node_mk π k v κ))

end Cfg

section Equivariance

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem TAct.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : TAct sem (π • T) (π • p) (π • l) (π • T') (π • p') := by
  have hjh : ∀ {a : 𝔸} {Q : Fml} {x y : Part 𝔸 W Fml}, Join x (hdl W a Q) y →
      Join (π • x) (hdl W (π a) (π • Q)) (π • y) := fun {a Q x y} h => by
    have := NomSepAlg.join_smul π h
    rwa [smul_hdl] at this
  have hjc : ∀ {ℓ : 𝔸} {cl : LCell Fml} {x y : Part 𝔸 W Fml}, Join x (cell W ℓ cl) y →
      Join (π • x) (cell W (π ℓ) (π • cl)) (π • y) := fun {ℓ cl x y} h => by
    have := NomSepAlg.join_smul π h
    rwa [smul_cell] at this
  cases h with
  | fork a Q hn hj =>
    rw [Tbl.proof_smul_thIns]
    exact TAct.fork (π a) (π • Q) (FMap.smul_val_of_none π hn) (hjh hj)
  | stop a Q pq ht hq hj =>
    rw [Tbl.proof_smul_thIns]
    exact TAct.stop (π a) (π • Q) (π • pq) (FMap.smul_val_of_some π ht) (hsem π _ _ hq)
      (NomSepAlg.join_smul π hj)
  | join a Q pq hj ht hj' =>
    rw [Tbl.proof_smul_thDel]
    exact TAct.join (π a) (π • Q) (π • pq) (hjh hj) (FMap.smul_val_of_some π ht)
      (NomSepAlg.join_smul π hj')
  | detach a Q e hj hemp ht he =>
    rw [Tbl.proof_smul_thDel]
    refine TAct.detach (π a) (π • Q) (π • e) (hjh hj) (fun pq hpq => ?_)
      (FMap.smul_val_of_some π ht) ?_
    · have h1 := hsem π⁻¹ _ _ hpq
      rw [inv_smul_smul] at h1
      have h2 := hemp _ h1
      rw [inv_smul_eq_iff] at h2
      rw [h2]
      exact NomSepAlg.smul_emp π
    · cases e with
      | running => rfl
      | stopped q =>
        have he' : q = emp := he
        show π • q = emp
        rw [he']
        exact NomSepAlg.smul_emp π
  | newlock ℓ R pR hP hn hR hj hj' =>
    rw [Tbl.proof_smul_lkIns]
    exact TAct.newlock (π ℓ) (π • R) (π • pR) (hP.smul hsem π) (FMap.smul_val_of_none π hn)
      (hsem π _ _ hR) (NomSepAlg.join_smul π hj) (hjc hj')
  | acquire ℓ cl r hh hj ht hj₁ hj' =>
    rw [Tbl.proof_smul_lkIns]
    exact TAct.acquire (π ℓ) (π • cl) (π • r) hh (hjc hj) (FMap.smul_val_of_some π ht) (hjc hj₁)
      (NomSepAlg.join_smul π hj')
  | release ℓ cl pR hh hj ht hR hj₁ hj' =>
    rw [Tbl.proof_smul_lkIns]
    exact TAct.release (π ℓ) (π • cl) (π • pR) hh (hjc hj) (FMap.smul_val_of_some π ht)
      (hsem π _ _ hR) (NomSepAlg.join_smul π hj₁) (hjc hj')
  | destroy ℓ R r hj ht hj' =>
    rw [Tbl.proof_smul_lkDel]
    exact TAct.destroy (π ℓ) (π • R) (π • r) (hjc hj) (FMap.smul_val_of_some π ht)
      (NomSepAlg.join_smul π hj')

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Lbl.proof_plain_smul (π : FinPerm 𝔸) {l : Lbl 𝔸 W Fml} (h : l.plain) : (π • l).plain := by
  cases l <;> exact h

theorem EAct.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : EAct sem (π • T) (π • p) (π • l) (π • T') (π • p') := by
  have hjr : ∀ {a : 𝔸} {Q : Fml} {x y : Part 𝔸 W Fml}, Join x (runTok W a Q) y →
      Join (π • x) (runTok W (π a) (π • Q)) (π • y) := fun {a Q x y} h => by
    have := NomSepAlg.join_smul π h
    rwa [smul_runTok] at this
  cases h with
  | fork a Q hact hj => exact .fork (π a) (π • Q) (hact.proof_smul hsem π) (hjr hj)
  | stop a Q pq hj ht hact =>
    exact .stop (π a) (π • Q) (π • pq) (hjr hj) (FMap.smul_val_of_some π ht) (hact.proof_smul hsem π)
  | gone a Q pq hj ht hq =>
    exact .gone (π a) (π • Q) (π • pq) (hjr hj) (FMap.smul_val_of_none π ht) (hsem π _ _ hq)
  | node hl hact => exact .node (Lbl.proof_plain_smul π hl) (hact.proof_smul hsem π)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Tbl.Agree.proof_smul (π : FinPerm 𝔸) {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (h : T.Agree z) :
    (π • T).Agree (π • z) where
  hdls a := by
    show (π • z.2.1).val a = ((π • T.th).val a).map fun e => (⟨e.1⟩ : Excl Fml)
    rw [FMap.smul_val, FMap.smul_val, h.hdls]
    cases T.th.val (π⁻¹ a) <;> rfl
  cells ℓ := by
    show (π • z.2.2.1).val ℓ = ((π • T.lk).val ℓ).map fun e => LCell.full e.2.isHeld e.1
    rw [FMap.smul_val, FMap.smul_val, h.cells]
    cases T.lk.val (π⁻¹ ℓ) with
    | none => rfl
    | some e =>
      obtain ⟨R, e⟩ := e
      cases e <;> rfl
  runs a Q hv := by
    have hv' : (π • T.th).val a = some (Q, .running) := hv
    rw [FMap.smul_val] at hv'
    show (π • z.2.2.2).val a = _
    rw [FMap.smul_val]
    cases hT : T.th.val (π⁻¹ a) with
    | none => rw [hT] at hv'; cases hv'
    | some e =>
      obtain ⟨Q₀, e⟩ := e
      rw [hT] at hv'
      cases e with
      | running =>
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hv')
        rw [h.runs _ _ hT]
        rfl
      | stopped q => cases hv'
  stopped a Q p hv := by
    have hv' : (π • T.th).val a = some (Q, .stopped p) := hv
    rw [FMap.smul_val] at hv'
    show (π • z.2.2.2).val a = _
    rw [FMap.smul_val]
    cases hT : T.th.val (π⁻¹ a) with
    | none => rw [hT] at hv'; cases hv'
    | some e =>
      obtain ⟨Q₀, e⟩ := e
      rw [hT] at hv'
      cases e with
      | running => cases hv'
      | stopped q =>
        rw [h.stopped _ _ _ hT]
        rfl

theorem Tbl.Good.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T : Tbl 𝔸 W Fml} (h : T.Good sem) : (π • T).Good sem where
  free ℓ R r e := by
    have h1 := hsem π _ _ (h.free (π⁻¹ ℓ) (π⁻¹ • R) (π⁻¹ • r) (FMap.proof_val_of_smul_val e))
    rwa [smul_inv_smul, smul_inv_smul] at h1
  stopped a Q p e := by
    have h1 := hsem π _ _ (h.stopped (π⁻¹ a) (π⁻¹ • Q) (π⁻¹ • p) (FMap.proof_val_of_smul_val e))
    rwa [smul_inv_smul, smul_inv_smul] at h1
  precise ℓ e he := by
    have h1 : Precise sem (π • π⁻¹ • e.1) :=
      (h.precise (π⁻¹ ℓ) (π⁻¹ • e) (FMap.proof_val_of_smul_val he)).smul hsem π
    rwa [smul_inv_smul] at h1

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem FitsAt.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) :
    FitsAt sem (π • σ) (π • g) (π • z) where
  prod := by
    rw [Cfg.proof_slots_smul]
    exact Cfg.proof_prod_smul π h.prod
  agree := h.agree.proof_smul π
  good := h.good.proof_smul hsem π
  out := by
    rw [Cfg.proof_smul_pool, Cfg.proof_smul_out, FMap.smul_dom, FMap.smul_dom]
    exact (Finset.disjoint_map _).2 h.out

variable {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_cast {σ σ' σ'' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N B' N' : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hB : B = B') (hN : N = N') (hσ : σ' = σ'') :
    Step M sem σ g t B' N' σ'' := by
  subst hB hN hσ
  exact h

theorem Step.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    Step M sem (π • σ) (π • g) (π t) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • σ') := by
  cases h with
  | @base k v κ p e z B b w' h' ht hbj hj hact hj' =>
    refine (Step.base (v := π • v) (κ := fun r => π • κ (π⁻¹ • r)) (e := π • e) (z := π • z) (b := π • b)
      (w' := π • w') (h' := π • h') (Cfg.proof_pool_smul_node π ht) ?_ (NomSepAlg.join_smul π hj)
      (hact.smul hE π) (NomSepAlg.join_smul π hj')).proof_cast rfl ?_ ?_
    · have h1 := Cfg.proof_prod_smul π hbj
      rwa [Finset.image_erase (MulAction.injective π), ← Cfg.proof_slots_smul] at h1
    · rw [Finset.map_union, map_supp, map_supp]
      rfl
    · rw [Cfg.proof_smul_setThr]
      exact congrArg (fun r => (π • σ).setThr (π t) (π • κ r) (π • h', (π • p).2))
        (inv_smul_smul π b)
  | @fork P Q κ p pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    have hz' := Cfg.proof_prod_smul π hz
    rw [← Cfg.proof_slots_smul] at hz'
    refine (Step.fork (P := π • P) (Q := π • Q) (κ := fun r => π • κ (π⁻¹ • r)) (a := π a) (Cfg.proof_pool_smul_node π ht)
      (hP.smul hsem π) (hsem π _ _ hpc) (NomSepAlg.join_smul π hsplit)
      (fun h => hap (FMap.mem_smul_dom.1 h)) (fun h => hao (FMap.mem_smul_dom.1 h))
      (hact.proof_smul hsem π) hz'
      (fun h => haz (FMap.mem_smul_dom (m := z.2.2.2).1 h))).proof_cast
      (Finset.map_singleton π.toEmbedding a).symm (Finset.map_singleton π.toEmbedding a).symm ?_
    have e : π⁻¹ • (Sum.inl (π a) : 𝔸 ⊕ PUnit) = Sum.inl a :=
      congrArg Sum.inl (FinPerm.inv_apply_self π a)
    rw [Cfg.proof_smul_setTok, Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl, Cfg.proof_smul_setThr]
    exact congrArg (fun r => ((((π • σ).setThr (π a) (π • κ (Sum.inr PUnit.unit)) (π • pc)).withTbl
      (π • T')).setThr (π t) (π • κ r) (π • pp')).setTok (π a) (π • Q)) e
  | @stop κ p Q ht htok hth hpQ =>
    exact (Step.stop (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (FMap.smul_val_of_some π htok) (FMap.smul_val_of_some π hth) (hsem π _ _ hpQ)).proof_cast rfl rfl
      (by rw [Cfg.proof_smul_dropTok, Cfg.proof_smul_dropThr, Cfg.proof_smul_withTbl, Tbl.proof_smul_thIns]; rfl)
  | @stopRest κ p r' Q ht htok hpQ hth hj =>
    exact (Step.stopRest (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (FMap.smul_val_of_some π htok) (hsem π _ _ hpQ)
      (FMap.smul_val_of_none π hth) (NomSepAlg.join_smul π hj)).proof_cast rfl rfl
      (by rw [Cfg.proof_smul_dropTok, Cfg.proof_smul_setRest, Cfg.proof_smul_dropThr])
  | @ret x p ht =>
    have ht' : (π • σ).pool.val (π t) = some (Tree.ret (π • x), π • p) :=
      (FMap.smul_val_of_some π ht).trans (congrArg (fun c => some (c, π • p)) (Tree.smul_ret π x))
    exact (Step.ret ht').proof_cast rfl rfl (by rw [Cfg.proof_smul_putOut, Cfg.proof_smul_dropThr])
  | @join a κ p pq p' T' ht hact =>
    exact (Step.join (a := π a) (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast rfl (map_supp π pq).symm
      (by rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]; rfl)
  | @detach a κ p p' T' ht hact =>
    exact (Step.detach (a := π a) (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast rfl rfl (by rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]; rfl)
  | @newlock R κ p r p' ℓ T' ht hact =>
    refine (Step.newlock (R := π • R) (κ := fun r => π • κ (π⁻¹ • r)) (ℓ := π ℓ) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast (Finset.map_singleton π.toEmbedding ℓ).symm
      (Finset.map_singleton π.toEmbedding ℓ).symm ?_
    rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]
    exact congrArg (fun r => ((π • σ).withTbl (π • T')).setThr (π t) (π • κ r) (π • p'))
      (FinPerm.inv_apply_self π ℓ)
  | @acquire ℓ κ p r p' T' ht hact =>
    exact (Step.acquire (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast rfl (map_supp π r).symm
      (by rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]; rfl)
  | @release ℓ κ p r p' T' ht hact =>
    exact (Step.release (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast rfl rfl (by rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]; rfl)
  | @destroy ℓ κ p r p' T' ht hact =>
    exact (Step.destroy (ℓ := π ℓ) (κ := fun r => π • κ (π⁻¹ • r)) (Cfg.proof_pool_smul_node π ht)
      (hact.proof_smul hsem π)).proof_cast rfl (map_supp π r).symm
      (by rw [Cfg.proof_smul_setThr, Cfg.proof_smul_withTbl]; rfl)

theorem Move.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : Move sem (π • σ) (π • g) (π • l) (π • σ') (π • g') := by
  cases h with
  | quiet h => exact Move.quiet (congrArg (fun x : Tok 𝔸 Fml => π • x) h)
  | @node _ l₀ T' hact hn =>
    refine Move.node (hact.proof_smul hsem π) ?_
    rw [Lbl.proof_new_smul, Cfg.proof_smul_pool, Cfg.proof_smul_out, FMap.smul_dom, FMap.smul_dom,
      ← Finset.map_union]
    exact (Finset.disjoint_map _).2 hn
  | @cont _ t x p p' ho hpp' hj =>
    rw [Cfg.proof_smul_dropTok, Cfg.proof_smul_dropOut]
    have hpp := NomSepAlg.join_smul π hpp'
    rw [show π • σ.tokPart t = (π • σ).tokPart (π t) from (Cfg.proof_part_smul π σ g (.tok t)).symm]
      at hpp
    rw [MvLbl.smul_cont, Cfg.proof_smul_tok_val]
    exact Move.cont (FMap.smul_val_of_some π ho) hpp (NomSepAlg.join_smul π hj)

end Equivariance

section Names

variable {𝔸 : Type u}

theorem proof_supports_map_iff {A L : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) L]
    {f : A → L} (hf : Function.Injective f) (he : ∀ (π : FinPerm 𝔸) x, π • f x = f (π • x))
    {s : Set 𝔸} {x : A} : Supports s (f x) ↔ Supports s x :=
  ⟨fun h π hπ => hf ((he π x).symm.trans (h π hπ)), fun h π hπ => by rw [he, h π hπ]⟩

theorem proof_supports_pair {A B : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) B]
    {s : Set 𝔸} {x : A} {y : B} (hx : Supports s x) (hy : Supports s y) : Supports s (x, y) :=
  fun π hπ => Prod.ext (hx π hπ) (hy π hπ)

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supports_iff_supp {A : Type*} [Nominal 𝔸 A] {s : Finset 𝔸} {x : A} :
    Supports (↑s : Set 𝔸) x ↔ supp x ⊆ s :=
  ⟨supp_subset, fun h => (supp_supports x).mono (Finset.coe_subset.2 h)⟩

variable {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem Lbl.proof_supports_iff {s : Finset 𝔸} {l : Lbl 𝔸 W Fml} :
    Supports (↑s : Set 𝔸) l ↔ l.names ⊆ s := by
  cases l with
  | fork a Q =>
    refine (proof_supports_map_iff (f := fun x : 𝔸 × Fml => (Lbl.fork x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (a, Q)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((a, Q) : 𝔸 × Fml) ↔ {a} ∪ supp Q ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]
  | stop a p =>
    refine (proof_supports_map_iff (f := fun x : 𝔸 × Part 𝔸 W Fml => (Lbl.stop x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (a, p)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((a, p) : 𝔸 × Part 𝔸 W Fml) ↔ {a} ∪ supp p ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]
  | join a p =>
    refine (proof_supports_map_iff (f := fun x : 𝔸 × Part 𝔸 W Fml => (Lbl.join x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (a, p)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((a, p) : 𝔸 × Part 𝔸 W Fml) ↔ {a} ∪ supp p ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]
  | detach a =>
    refine (proof_supports_map_iff (f := fun x : 𝔸 => (Lbl.detach x : Lbl 𝔸 W Fml))
      (x := a) ?_ (fun _ _ => rfl)).trans ?_
    · intro a b h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) a ↔ {a} ⊆ s
      rw [proof_supports_iff_supp, supp_name]
  | newlock ℓ R r =>
    refine (proof_supports_map_iff
      (f := fun x : 𝔸 × Fml × Part 𝔸 W Fml => (Lbl.newlock x.1 x.2.1 x.2.2 : Lbl 𝔸 W Fml))
      (x := (ℓ, R, r)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q, p⟩ ⟨b, R, q⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((ℓ, R, r) : 𝔸 × Fml × Part 𝔸 W Fml) ↔ {ℓ} ∪ (supp R ∪ supp r) ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_prod, supp_name]
  | acquire ℓ r =>
    refine (proof_supports_map_iff
      (f := fun x : 𝔸 × Part 𝔸 W Fml => (Lbl.acquire x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (ℓ, r)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((ℓ, r) : 𝔸 × Part 𝔸 W Fml) ↔ {ℓ} ∪ supp r ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]
  | release ℓ r =>
    refine (proof_supports_map_iff
      (f := fun x : 𝔸 × Part 𝔸 W Fml => (Lbl.release x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (ℓ, r)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((ℓ, r) : 𝔸 × Part 𝔸 W Fml) ↔ {ℓ} ∪ supp r ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]
  | destroy ℓ r =>
    refine (proof_supports_map_iff
      (f := fun x : 𝔸 × Part 𝔸 W Fml => (Lbl.destroy x.1 x.2 : Lbl 𝔸 W Fml))
      (x := (ℓ, r)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q⟩ ⟨b, R⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((ℓ, r) : 𝔸 × Part 𝔸 W Fml) ↔ {ℓ} ∪ supp r ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_name]

theorem MvLbl.proof_supports_iff [Nominal 𝔸 X] {s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} :
    Supports (↑s : Set 𝔸) l ↔ l.names ⊆ s := by
  cases l with
  | quiet => exact ⟨fun _ => Finset.empty_subset _, fun _ _ _ => rfl⟩
  | node l =>
    refine (proof_supports_map_iff (f := fun x : Lbl 𝔸 W Fml => (MvLbl.node x : MvLbl 𝔸 W Fml X))
      (x := l) ?_ (fun _ _ => rfl)).trans Lbl.proof_supports_iff
    intro a b h
    cases h
    rfl
  | cont t x p o =>
    refine (proof_supports_map_iff
      (f := fun y : 𝔸 × X × Part 𝔸 W Fml × Option Fml =>
        (MvLbl.cont y.1 y.2.1 y.2.2.1 y.2.2.2 : MvLbl 𝔸 W Fml X))
      (x := (t, x, p, o)) ?_ (fun _ _ => rfl)).trans ?_
    · rintro ⟨a, Q, p, o⟩ ⟨b, R, q, o'⟩ h
      cases h
      rfl
    · show Supports (↑s : Set 𝔸) ((t, x, p, o) : 𝔸 × X × Part 𝔸 W Fml × Option Fml) ↔
        {t} ∪ (supp x ∪ (supp p ∪ supp o)) ⊆ s
      rw [proof_supports_iff_supp, supp_prod, supp_prod, supp_prod, supp_name]

theorem MvLbl.proof_given_subset_names [Nominal 𝔸 X] (l : MvLbl 𝔸 W Fml X) : l.given ⊆ l.names := by
  cases l with
  | quiet => exact Finset.empty_subset _
  | node l => cases l <;>
      first
        | exact Finset.empty_subset _
        | exact Finset.subset_union_right
  | cont t x p o => exact Finset.Subset.refl _

omit [Infinite 𝔸] in
theorem Tbl.proof_supports_iff {s : Set 𝔸} {T : Tbl 𝔸 W Fml} :
    Supports s T ↔ Supports s T.lk ∧ Supports s T.th :=
  ⟨fun h => ⟨fun π hπ => congrArg Tbl.lk (h π hπ), fun π hπ => congrArg Tbl.th (h π hπ)⟩,
    fun h π hπ => by
      show (⟨π • T.lk, π • T.th⟩ : Tbl 𝔸 W Fml) = T
      rw [h.1 π hπ, h.2 π hπ]⟩

section TblOps

variable {s : Set 𝔸} {T : Tbl 𝔸 W Fml} {a : 𝔸}

omit [Infinite 𝔸] in
theorem Tbl.proof_supports_thIns {e : Fml × ThrE (Part 𝔸 W Fml)} (h : Supports s T) (ha : a ∈ s)
    (he : Supports s e) : Supports s (T.thIns a e) := fun π hπ => by
  rw [Tbl.proof_smul_thIns, h π hπ, hπ a ha, he π hπ]

omit [Infinite 𝔸] in
theorem Tbl.proof_supports_thDel (h : Supports s T) (ha : a ∈ s) : Supports s (T.thDel a) :=
  fun π hπ => by rw [Tbl.proof_smul_thDel, h π hπ, hπ a ha]

omit [Infinite 𝔸] in
theorem Tbl.proof_supports_lkIns {e : Fml × LockE (Part 𝔸 W Fml)} (h : Supports s T) (ha : a ∈ s)
    (he : Supports s e) : Supports s (T.lkIns a e) := fun π hπ => by
  rw [Tbl.proof_smul_lkIns, h π hπ, hπ a ha, he π hπ]

omit [Infinite 𝔸] in
theorem Tbl.proof_supports_lkDel (h : Supports s T) (ha : a ∈ s) : Supports s (T.lkDel a) :=
  fun π hπ => by rw [Tbl.proof_smul_lkDel, h π hπ, hπ a ha]

end TblOps

theorem Tbl.proof_supports_th {s : Finset 𝔸} {T : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {e : ThrE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) T) (ht : T.th.val a = some (Q, e)) :
    a ∈ s ∧ supp Q ⊆ s ∧ Supports (↑s : Set 𝔸) e := by
  have h1 := Tbl.proof_supports_iff.1 h
  have h2 := FMap.proof_supports_val h1.2 ht
  exact ⟨FMap.proof_dom_subset_of_supports h1.2 (FMap.mem_dom_of_eq_some ht),
    supp_subset fun π hπ => congrArg Prod.fst (h2 π hπ), fun π hπ => congrArg Prod.snd (h2 π hπ)⟩

theorem Tbl.proof_supports_lk {s : Finset 𝔸} {T : Tbl 𝔸 W Fml} {ℓ : 𝔸} {R : Fml}
    {e : LockE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) T) (ht : T.lk.val ℓ = some (R, e)) :
    ℓ ∈ s ∧ supp R ⊆ s ∧ Supports (↑s : Set 𝔸) e := by
  have h1 := Tbl.proof_supports_iff.1 h
  have h2 := FMap.proof_supports_val h1.1 ht
  exact ⟨FMap.proof_dom_subset_of_supports h1.1 (FMap.mem_dom_of_eq_some ht),
    supp_subset fun π hπ => congrArg Prod.fst (h2 π hπ), fun π hπ => congrArg Prod.snd (h2 π hπ)⟩

theorem ThrE.proof_supp_of_stopped {s : Finset 𝔸} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) (ThrE.stopped p)) : supp p ⊆ s :=
  supp_subset fun π hπ => by
    have := h π hπ
    exact ThrE.stopped.inj this

theorem LockE.proof_supp_of_free {s : Finset 𝔸} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) (LockE.free p)) : supp p ⊆ s :=
  supp_subset fun π hπ => by
    have := h π hπ
    exact LockE.free.inj this

theorem ThrE.proof_supports_stopped {s : Finset 𝔸} {p : Part 𝔸 W Fml} (h : supp p ⊆ s) :
    Supports (↑s : Set 𝔸) (ThrE.stopped p) := fun π hπ =>
  congrArg ThrE.stopped (proof_supports_iff_supp.2 h π hπ)

theorem LockE.proof_supports_free {s : Finset 𝔸} {p : Part 𝔸 W Fml} (h : supp p ⊆ s) :
    Supports (↑s : Set 𝔸) (LockE.free p) := fun π hπ =>
  congrArg LockE.free (proof_supports_iff_supp.2 h π hπ)

theorem TAct.proof_supp_part (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') : supp p' ⊆ supp p ∪ l.names := by
  have hW' := part_W1 (Fml := Fml) hW
  intro x hx
  cases h with
  | fork a Q hn hj =>
    rw [hW' _ _ _ hj, supp_hdl] at hx
    simp only [Lbl.names, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  | stop a Q pq ht hq hj =>
    rw [hW' _ _ _ hj]
    simp only [Finset.mem_union]
    tauto
  | join a Q pq hj ht hj' =>
    rw [hW' _ _ _ hj'] at hx
    rw [hW' _ _ _ hj]
    simp only [Lbl.names, Finset.mem_union] at hx ⊢
    tauto
  | detach a Q e hj hemp ht he =>
    rw [hW' _ _ _ hj]
    simp only [Finset.mem_union]
    tauto
  | newlock ℓ R pR hP hn hR hj hj' =>
    rw [hW' _ _ _ hj', supp_cell] at hx
    rw [hW' _ _ _ hj]
    simp only [Lbl.names, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx
    · tauto
    · tauto
    · exact Or.inr (Or.inr (Or.inl hx))
  | acquire ℓ cl r hh hj ht hj₁ hj' =>
    rw [hW' _ _ _ hj', hW' _ _ _ hj₁, supp_cell] at hx
    rw [hW' _ _ _ hj, supp_cell]
    simp only [Lbl.names, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with (hx | hx | hx) | hx
    · tauto
    · tauto
    · exact Or.inl (Or.inr (Or.inr hx))
    · tauto
  | release ℓ cl pR hh hj ht hR hj₁ hj' =>
    rw [hW' _ _ _ hj', supp_cell] at hx
    rw [hW' _ _ _ hj, hW' _ _ _ hj₁, supp_cell]
    simp only [Lbl.names, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx
    · tauto
    · tauto
    · exact Or.inl (Or.inr (Or.inr hx))
  | destroy ℓ R r hj ht hj' =>
    rw [hW' _ _ _ hj'] at hx
    rw [hW' _ _ _ hj]
    simp only [Lbl.names, Finset.mem_union] at hx ⊢
    tauto

theorem TAct.proof_names_subset (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') : l.names ⊆ l.head ∪ supp p ∪ l.given := by
  have hW' := part_W1 (Fml := Fml) hW
  intro x hx
  cases h with
  | fork a Q hn hj => exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  | stop a Q pq ht hq hj =>
    rw [hW' _ _ _ hj]
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  | join a Q pq hj ht hj' =>
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  | detach a Q e hj hemp ht he => exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  | newlock ℓ R pR hP hn hR hj hj' =>
    rw [hW' _ _ _ hj]
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  | acquire ℓ cl r hh hj ht hj₁ hj' =>
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  | release ℓ cl pR hh hj ht hR hj₁ hj' =>
    rw [hW' _ _ _ hj, hW' _ _ _ hj₁]
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  | destroy ℓ R r hj ht hj' =>
    simp only [Lbl.names, Lbl.head, Lbl.given, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

theorem TAct.proof_given_subset {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : TAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T) : l.given ⊆ s := by
  cases h with
  | join a Q pq hj ht hj' => exact ThrE.proof_supp_of_stopped (Tbl.proof_supports_th hT ht).2.2
  | acquire ℓ cl r hh hj ht hj₁ hj' => exact LockE.proof_supp_of_free (Tbl.proof_supports_lk hT ht).2.2
  | destroy ℓ R r hj ht hj' => exact LockE.proof_supp_of_free (Tbl.proof_supports_lk hT ht).2.2
  | _ => exact Finset.empty_subset _

theorem TAct.proof_supports_tbl {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : TAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T)
    (hl : l.names ⊆ s) : Supports (↑s : Set 𝔸) T' := by
  have hrun : Supports (↑s : Set 𝔸) (ThrE.running : ThrE (Part 𝔸 W Fml)) := fun _ _ => rfl
  have hheld : Supports (↑s : Set 𝔸) (LockE.held : LockE (Part 𝔸 W Fml)) := fun _ _ => rfl
  cases h with
  | fork a Q hn hj =>
    exact Tbl.proof_supports_thIns hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self a)))
      (proof_supports_pair (proof_supports_iff_supp.2 fun x hx => hl (Finset.mem_union_right _ hx)) hrun)
  | stop a Q pq ht hq hj =>
    exact Tbl.proof_supports_thIns hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self a)))
      (proof_supports_pair (proof_supports_iff_supp.2 (Tbl.proof_supports_th hT ht).2.1)
        (ThrE.proof_supports_stopped fun x hx => hl (Finset.mem_union_right _ hx)))
  | join a Q pq hj ht hj' =>
    exact Tbl.proof_supports_thDel hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self a)))
  | detach a Q e hj hemp ht he => exact Tbl.proof_supports_thDel hT (hl (Finset.mem_singleton_self a))
  | newlock ℓ R pR hP hn hR hj hj' =>
    exact Tbl.proof_supports_lkIns hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)))
      (proof_supports_pair
        (proof_supports_iff_supp.2 fun x hx =>
          hl (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
        (LockE.proof_supports_free fun x hx =>
          hl (Finset.mem_union_right _ (Finset.mem_union_right _ hx))))
  | acquire ℓ cl r hh hj ht hj₁ hj' =>
    exact Tbl.proof_supports_lkIns hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)))
      (proof_supports_pair (proof_supports_iff_supp.2 (Tbl.proof_supports_lk hT ht).2.1) hheld)
  | release ℓ cl pR hh hj ht hR hj₁ hj' =>
    exact Tbl.proof_supports_lkIns hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)))
      (proof_supports_pair (proof_supports_iff_supp.2 (Tbl.proof_supports_lk hT ht).2.1)
        (LockE.proof_supports_free fun x hx => hl (Finset.mem_union_right _ hx)))
  | destroy ℓ R r hj ht hj' =>
    exact Tbl.proof_supports_lkDel hT (hl (Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)))

theorem EAct.proof_given_subset {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : EAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T) : l.given ⊆ s := by
  cases h with
  | fork a Q hact hj => exact Finset.empty_subset _
  | stop a Q pq hj ht hact => exact Finset.empty_subset _
  | gone a Q pq hj ht hq => exact Finset.empty_subset _
  | node hl hact => exact hact.proof_given_subset hT

theorem EAct.proof_supports_tbl {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : EAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T)
    (hl : l.names ⊆ s) : Supports (↑s : Set 𝔸) T' := by
  cases h with
  | fork a Q hact hj => exact hact.proof_supports_tbl hT hl
  | stop a Q pq hj ht hact => exact hact.proof_supports_tbl hT hl
  | gone a Q pq hj ht hq => exact hT
  | node hl' hact => exact hact.proof_supports_tbl hT hl

section CfgNames

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.Tree.proof_supports_node_arg {s : Set 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree S.R X} (h : Supports s (Tree.node (R := S.R) ⟨k, v⟩ κ)) :
    Supports s v := fun π hπ => by
  have h1 := h π hπ
  rw [Tree.smul_node_mk] at h1
  exact (Tree.node_mk_inj h1).1

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.Tree.proof_supports_of_ret {s : Set 𝔸} {x : X}
    (h : Supports s (Tree.ret x : Tree S.R X)) : Supports s x := fun π hπ =>
  Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))

theorem proof_mem_of_supports_name {s : Finset 𝔸} {a : 𝔸} (h : Supports (↑s : Set 𝔸) a) : a ∈ s :=
  Finset.singleton_subset_iff.1 (by
    rw [← supp_name]
    exact supp_subset h)

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_iff {s : Set 𝔸} {σ : Cfg 𝔸 S W Fml X} :
    Supports s σ ↔
      Supports s σ.toTbl ∧ Supports s σ.pool ∧ Supports s σ.out ∧ Supports s σ.rest ∧
        Supports s σ.tok :=
  ⟨fun h => ⟨fun π hπ => congrArg Cfg.toTbl (h π hπ), fun π hπ => congrArg Cfg.pool (h π hπ),
      fun π hπ => congrArg Cfg.out (h π hπ), fun π hπ => congrArg Cfg.rest (h π hπ),
      fun π hπ => congrArg Cfg.tok (h π hπ)⟩,
    fun h π hπ => by
      show (⟨π • σ.toTbl, π • σ.pool, π • σ.tok, π • σ.out, π • σ.rest⟩ : Cfg 𝔸 S W Fml X) = σ
      rw [h.1 π hπ, h.2.1 π hπ, h.2.2.1 π hπ, h.2.2.2.1 π hπ, h.2.2.2.2 π hπ]⟩

section CfgOps

variable {s : Set 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_tbl (h : Supports s σ) : Supports s σ.toTbl := (Cfg.proof_supports_iff.1 h).1

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_withTbl {T : Tbl 𝔸 W Fml} (h : Supports s σ) (hT : Supports s T) :
    Supports s (σ.withTbl T) := fun π hπ => by
  rw [Cfg.proof_smul_withTbl, h π hπ, hT π hπ]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_setThr {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Supports s σ) (ht : t ∈ s) (hc : Supports s c) (hp : Supports s p) :
    Supports s (σ.setThr t c p) := fun π hπ => by
  rw [Cfg.proof_smul_setThr, h π hπ, hπ t ht, hc π hπ, hp π hπ]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_dropThr (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropThr t) :=
  fun π hπ => by rw [Cfg.proof_smul_dropThr, h π hπ, hπ t ht]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_setTok {Q : Fml} (h : Supports s σ) (ht : t ∈ s) (hQ : Supports s Q) :
    Supports s (σ.setTok t Q) := fun π hπ => by
  rw [Cfg.proof_smul_setTok, h π hπ, hπ t ht, hQ π hπ]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_dropTok (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropTok t) :=
  fun π hπ => by rw [Cfg.proof_smul_dropTok, h π hπ, hπ t ht]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_putOut {x : X} {p : Part 𝔸 W Fml} (h : Supports s σ) (ht : t ∈ s)
    (hx : Supports s x) (hp : Supports s p) : Supports s (σ.putOut t x p) := fun π hπ => by
  rw [Cfg.proof_smul_putOut, h π hπ, hπ t ht, hx π hπ, hp π hπ]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_dropOut (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropOut t) :=
  fun π hπ => by rw [Cfg.proof_smul_dropOut, h π hπ, hπ t ht]

omit [Infinite 𝔸] in
theorem Cfg.proof_supports_setRest {r : Part 𝔸 W Fml} (h : Supports s σ) (hr : Supports s r) :
    Supports s (σ.setRest r) := fun π hπ => by
  rw [Cfg.proof_smul_setRest, h π hπ, hr π hπ]

end CfgOps

variable {s : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸}

theorem Cfg.proof_supports_thr {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) σ) (ht : σ.pool.val t = some (c, p)) :
    t ∈ s ∧ Supports (↑s : Set 𝔸) c ∧ supp p ⊆ s := by
  have h1 := (Cfg.proof_supports_iff.1 h).2.1
  have h2 := FMap.proof_supports_val h1 ht
  exact ⟨FMap.proof_dom_subset_of_supports h1 (FMap.mem_dom_of_eq_some ht),
    fun π hπ => congrArg Prod.fst (h2 π hπ), supp_subset fun π hπ => congrArg Prod.snd (h2 π hπ)⟩

theorem Cfg.proof_supports_out {x : X} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) σ) (ht : σ.out.val t = some (x, p)) :
    t ∈ s ∧ supp x ⊆ s ∧ supp p ⊆ s := by
  have h1 := (Cfg.proof_supports_iff.1 h).2.2.1
  have h2 := FMap.proof_supports_val h1 ht
  exact ⟨FMap.proof_dom_subset_of_supports h1 (FMap.mem_dom_of_eq_some ht),
    supp_subset fun π hπ => congrArg Prod.fst (h2 π hπ),
    supp_subset fun π hπ => congrArg Prod.snd (h2 π hπ)⟩

theorem Cfg.proof_supp_rest (h : Supports (↑s : Set 𝔸) σ) : supp σ.rest ⊆ s :=
  supp_subset (Cfg.proof_supports_iff.1 h).2.2.2.1

theorem Cfg.proof_supports_tok {Q : Fml} (h : Supports (↑s : Set 𝔸) σ) (ht : σ.tok.val t = some Q) :
    t ∈ s ∧ supp Q ⊆ s := by
  have h1 := (Cfg.proof_supports_iff.1 h).2.2.2.2
  exact ⟨FMap.proof_dom_subset_of_supports h1 (FMap.mem_dom_of_eq_some ht),
    supp_subset (FMap.proof_supports_val h1 ht)⟩

theorem Cfg.proof_supp_tokPart (h : Supports (↑s : Set 𝔸) σ) : supp (σ.tokPart t) ⊆ s := by
  cases ht : σ.tok.val t with
  | none =>
    rw [Cfg.tokPart_none ht, supp_emp]
    exact Finset.empty_subset _
  | some Q =>
    obtain ⟨h1, h2⟩ := Cfg.proof_supports_tok h ht
    rw [Cfg.tokPart_of ht, supp_runTok]
    exact Finset.insert_subset h1 h2

theorem Cfg.proof_supp_tok_val (h : Supports (↑s : Set 𝔸) σ) : supp (σ.tok.val t) ⊆ s := by
  cases hQ : σ.tok.val t with
  | none =>
    rw [proof_supp_none]
    exact Finset.empty_subset _
  | some Q =>
    rw [proof_supp_some]
    exact (Cfg.proof_supports_tok h hQ).2

variable {M : Machine 𝔸 S W}

theorem proof_supports_node_step (hW : NomSepAlg.W1 𝔸 W) {s' : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (hss : s ⊆ s') (hσ : Supports (↑s : Set 𝔸) σ)
    (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p') (hh : l.head ⊆ s')
    (hg : l.given ⊆ s') (hc' : Supports (↑s' : Set 𝔸) c') :
    Supports (↑s' : Set 𝔸) ((σ.withTbl T').setThr t c' p') := by
  obtain ⟨hts, -, hp⟩ := Cfg.proof_supports_thr hσ ht
  have hσ' := hσ.mono (Finset.coe_subset.2 hss)
  have hl : l.names ⊆ s' :=
    (hact.proof_names_subset hW).trans (Finset.union_subset (Finset.union_subset hh (hp.trans hss)) hg)
  exact Cfg.proof_supports_setThr
    (Cfg.proof_supports_withTbl hσ' (hact.proof_supports_tbl (Cfg.proof_supports_tbl hσ') hl))
    (Finset.mem_coe.2 (hss hts)) hc'
    (proof_supports_iff_supp.2 ((hact.proof_supp_part hW).trans (Finset.union_subset (hp.trans hss) hl)))

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_made_subset {g : Part 𝔸 W Fml} {B N : Finset 𝔸} (h : Step M sem σ g t B N σ') :
    B ⊆ N := by
  cases h with
  | base _ _ _ hact _ =>
    obtain ⟨O, -, -, hB, -⟩ := hact
    exact hB.trans Finset.subset_union_right
  | fork _ _ _ _ _ _ _ _ _ => exact Finset.Subset.refl _
  | newlock _ _ => exact Finset.Subset.refl _
  | stop _ _ _ _ => exact Finset.empty_subset _
  | stopRest _ _ _ _ _ => exact Finset.empty_subset _
  | ret _ => exact Finset.empty_subset _
  | join _ _ => exact Finset.empty_subset _
  | detach _ _ => exact Finset.empty_subset _
  | acquire _ _ => exact Finset.empty_subset _
  | release _ _ => exact Finset.empty_subset _
  | destroy _ _ => exact Finset.empty_subset _

theorem Step.proof_supports (hW : NomSepAlg.W1 𝔸 W) {g : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ) :
    Supports (↑(s ∪ N) : Set 𝔸) σ' := by
  have hW' := part_W1 (Fml := Fml) hW
  have hσ' := hσ.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := N)))
  have hunit : ∀ s' : Finset 𝔸, Supports (↑s' : Set 𝔸) PUnit.unit.{u + 1} := fun _ _ _ => rfl
  cases h with
  | @base k v κ p e z B b w' h' ht hbj hj hact hj' =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hb : Supports (↑(s ∪ (supp z.1 ∪ supp (b, w'))) : Set 𝔸) b :=
      (supp_supports b).mono (Finset.coe_subset.2 fun x hx => by
        refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [supp_prod]
        exact Finset.mem_union_left _ hx)
    refine Cfg.proof_supports_setThr hσ' (Finset.mem_coe.2 (Finset.mem_union_left _ hts))
      (Tree.supports_sub_of_supports hc Finset.subset_union_left hb) (proof_supports_iff_supp.2 ?_)
    · intro x hx
      rw [supp_prod] at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [supp_prod, hW _ _ _ hj']
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
      · have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
        exact Finset.mem_union_left _ (hp (e ▸ Finset.mem_union_right _ hx))
  | @fork P Q κ p pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hPQ : Supports (↑s : Set 𝔸) ((P, Q) : Fml × Fml) := Tree.proof_supports_node_arg hc
    have hQ : supp Q ⊆ s := supp_subset fun π hπ => congrArg Prod.snd (hPQ π hπ)
    have ha : a ∈ s ∪ {a} := Finset.mem_union_right _ (Finset.mem_singleton_self a)
    have hl : (Lbl.fork a Q : Lbl 𝔸 W Fml).names ⊆ s ∪ {a} :=
      Finset.union_subset Finset.subset_union_right (hQ.trans Finset.subset_union_left)
    have e := hW' _ _ _ hsplit
    have hpc' : supp pc ⊆ s ∪ {a} := fun x hx =>
      Finset.mem_union_left _ (hp (e ▸ Finset.mem_union_left _ hx))
    have hpp : supp pp ⊆ s ∪ {a} := fun x hx =>
      Finset.mem_union_left _ (hp (e ▸ Finset.mem_union_right _ hx))
    have hinl : Supports (↑(s ∪ {a}) : Set 𝔸) (Sum.inl a : 𝔸 ⊕ PUnit.{u + 1}) := fun π hπ =>
      congrArg Sum.inl (hπ a (Finset.mem_coe.2 ha))
    have hinr : Supports (↑(s ∪ {a}) : Set 𝔸) (Sum.inr PUnit.unit : 𝔸 ⊕ PUnit.{u + 1}) :=
      fun _ _ => rfl
    exact Cfg.proof_supports_setTok (Cfg.proof_supports_setThr
      (Cfg.proof_supports_withTbl
        (Cfg.proof_supports_setThr hσ' (Finset.mem_coe.2 ha)
          (Tree.supports_sub_of_supports hc Finset.subset_union_left hinr)
          (proof_supports_iff_supp.2 hpc'))
        (hact.proof_supports_tbl (Cfg.proof_supports_tbl hσ') hl))
      (Finset.mem_coe.2 (Finset.mem_union_left _ hts))
      (Tree.supports_sub_of_supports hc Finset.subset_union_left hinl)
      (proof_supports_iff_supp.2 ((hact.proof_supp_part hW).trans (Finset.union_subset hpp hl))))
      (Finset.mem_coe.2 ha) (proof_supports_iff_supp.2 (hQ.trans Finset.subset_union_left))
  | @stop κ p Q ht htok hth hpQ =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hl : (Lbl.stop t p : Lbl 𝔸 W Fml).names ⊆ s ∪ ∅ :=
      (Finset.union_subset (Finset.singleton_subset_iff.2 hts) hp).trans Finset.subset_union_left
    have hact : TAct sem σ.toTbl p (.stop t p) (σ.toTbl.thIns t (Q, .stopped p)) emp :=
      .stop t Q p hth hpQ (join_emp p)
    have hts' := Finset.mem_coe.2 (Finset.mem_union_left (∅ : Finset 𝔸) hts)
    exact Cfg.proof_supports_dropTok (Cfg.proof_supports_dropThr
      (Cfg.proof_supports_withTbl hσ' (hact.proof_supports_tbl (Cfg.proof_supports_tbl hσ') hl)) hts') hts'
  | @stopRest κ p r' Q ht htok hpQ hth hj =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hts' := Finset.mem_coe.2 (Finset.mem_union_left (∅ : Finset 𝔸) hts)
    refine Cfg.proof_supports_dropTok (Cfg.proof_supports_setRest (Cfg.proof_supports_dropThr hσ' hts')
      (proof_supports_iff_supp.2 ?_)) hts'
    rw [hW' _ _ _ hj]
    exact (Finset.union_subset hp (Cfg.proof_supp_rest hσ)).trans Finset.subset_union_left
  | @ret x p ht =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hts' := Finset.mem_coe.2 (Finset.mem_union_left (∅ : Finset 𝔸) hts)
    exact Cfg.proof_supports_putOut (Cfg.proof_supports_dropThr hσ' hts') hts'
      ((Tree.proof_supports_of_ret hc).mono (Finset.coe_subset.2 Finset.subset_union_left))
      (proof_supports_iff_supp.2 (hp.trans Finset.subset_union_left))
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have ha : a ∈ s := proof_mem_of_supports_name (Tree.proof_supports_node_arg hc)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      ((Finset.singleton_subset_iff.2 ha).trans Finset.subset_union_left)
      Finset.subset_union_right
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (hunit _))
  | @detach a κ p p' T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have ha : a ∈ s := proof_mem_of_supports_name (Tree.proof_supports_node_arg hc)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      ((Finset.singleton_subset_iff.2 ha).trans Finset.subset_union_left)
      (Finset.empty_subset _)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (hunit _))
  | @newlock R κ p r p' ℓ T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hR : supp R ⊆ s := supp_subset (Tree.proof_supports_node_arg hc)
    have hℓ : ℓ ∈ s ∪ {ℓ} := Finset.mem_union_right _ (Finset.mem_singleton_self ℓ)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      (Finset.union_subset (Finset.singleton_subset_iff.2 hℓ) (hR.trans Finset.subset_union_left))
      (Finset.empty_subset _)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left
        (fun π hπ => hπ ℓ (Finset.mem_coe.2 hℓ)))
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hℓ : ℓ ∈ s := proof_mem_of_supports_name (Tree.proof_supports_node_arg hc)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      ((Finset.singleton_subset_iff.2 hℓ).trans Finset.subset_union_left)
      Finset.subset_union_right
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (hunit _))
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hℓ : ℓ ∈ s := proof_mem_of_supports_name (Tree.proof_supports_node_arg hc)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      ((Finset.singleton_subset_iff.2 hℓ).trans Finset.subset_union_left)
      (Finset.empty_subset _)
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (hunit _))
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨hts, hc, hp⟩ := Cfg.proof_supports_thr hσ ht
    have hℓ : ℓ ∈ s := proof_mem_of_supports_name (Tree.proof_supports_node_arg hc)
    exact proof_supports_node_step hW Finset.subset_union_left hσ ht hact
      ((Finset.singleton_subset_iff.2 hℓ).trans Finset.subset_union_left)
      Finset.subset_union_right
      (Tree.supports_sub_of_supports hc Finset.subset_union_left (hunit _))

theorem Move.proof_given_subset {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hσ : Supports (↑s : Set 𝔸) σ) : l.given ⊆ s := by
  cases h with
  | quiet _ => exact Finset.empty_subset _
  | node hact _ => exact hact.proof_given_subset (Cfg.proof_supports_tbl hσ)
  | @cont _ t x p p' ho _ _ =>
    obtain ⟨h1, h2, h3⟩ := Cfg.proof_supports_out hσ ho
    refine Finset.union_subset (Finset.singleton_subset_iff.2 h1)
      (Finset.union_subset h2 (Finset.union_subset h3 (Cfg.proof_supp_tok_val hσ)))

theorem Move.proof_supports {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hσ : Supports (↑s : Set 𝔸) σ) (hl : l.names ⊆ s) :
    Supports (↑s : Set 𝔸) σ' := by
  cases h with
  | quiet _ => exact hσ
  | node hact _ => exact Cfg.proof_supports_withTbl hσ (hact.proof_supports_tbl (Cfg.proof_supports_tbl hσ) hl)
  | cont ho _ _ =>
    have ht := Finset.mem_coe.2 (Cfg.proof_supports_out hσ ho).1
    exact Cfg.proof_supports_dropTok (Cfg.proof_supports_dropOut hσ ht) ht

end CfgNames

end Names

end Pool

end SSA
