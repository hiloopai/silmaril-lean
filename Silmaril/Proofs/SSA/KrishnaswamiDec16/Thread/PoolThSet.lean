module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolThSet.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_carry_th_of {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop} {a : 𝔸}
    {o : Option (Fml × ThrE (Part 𝔸 W Fml))} (hc : CarriesTh R ok a o)
    {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hR : R σ τ) (hok : ok s)
    (htbl : τ.toTbl = σ.toTbl.thSet a o) (hsa : s ≠ a) (hB : a ∉ B)
    (hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q : Fml),
      σ.pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) → Join p₀ (hdl W b Q) p → b ≠ a)
    (hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q : Fml),
      σ.pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) → Join p₀ (hdl W b Q) p → b ≠ a)
    (hs : τ.pool.val s = σ.pool.val s) (htok : τ.tok.val s = σ.tok.val s)
    (hwhole : ∀ z, BigJoin (σ.part g) σ.slots z → ∃ z', BigJoin (τ.part g') τ.slots z' ∧
      z'.1 = z.1 ∧ ∀ b ∈ B, b ∉ z.2.2.2.dom → b ∉ z'.2.2.2.dom)
    (hfork : ∀ b, B = {b} → b ∉ σ.pool.dom → b ∉ σ.out.dom →
      b ∉ τ.pool.dom ∧ b ∉ τ.out.dom ∧ ok b)
    (hrest : ∀ c p r', σ.pool.val s = some (c, p) → Join p σ.rest r' →
      ∃ r'', Join p τ.rest r'' ∧ R ((σ.dropThr s).setRest r') ((τ.dropThr s).setRest r'')) :
    ∃ τ', Step M sem τ g' s B N τ' ∧ R σ' τ' := by
  have hth : ∀ {b : 𝔸}, b ≠ a → τ.th.val b = σ.th.val b := fun hne => by
    rw [show τ.th = (σ.toTbl.thSet a o).th from congrArg Tbl.th htbl]
    exact Tbl.thSet_val_of_ne hne o
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    have hts : Slot.thr s ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
    have hz : BigJoin (σ.part g) σ.slots z₀ := by
      have h1 := BigJoin.put (Finset.notMem_erase _ _) he
        (show Join (σ.part g (.thr s)) e z₀ by rw [Cfg.part_thr_of ht]; exact hpe)
      rwa [Finset.insert_erase hts, Function.update_eq_self] at h1
    obtain ⟨z', hz', ez, -⟩ := hwhole z₀ hz
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hz' (hs.trans ht)
    have ee : e'.1 = e.1 := by
      have h1 : Join p.1 e'.1 z₀.1 := ez ▸ hpe'.1
      exact join_cancel (join_comm h1) (join_comm hpe.1)
    rw [← ez]
    exact ⟨_, Step.base (hs.trans ht) he' hpe' (by rw [ez]; exact hact) (by rw [ee]; exact hj'),
      hc.setThr _ _ hR hok⟩
  | @fork P Q κ p pc pp pp' z b T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨hap', hao', hokb⟩ := hfork b rfl hap hao
    obtain ⟨z', hz', -, hrun⟩ := hwhole z hz
    have hba : b ≠ a := fun e => hB (e ▸ Finset.mem_singleton_self b)
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hba (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.fork (hs.trans ht) hP hpc hsplit hap' hao' hact' hz'
        (hrun b (Finset.mem_singleton_self b) haz),
      hc.setTok Q (hc.setThr _ _ (hc.tbl T' (hc.setThr _ _ hR hokb) hea) hok) hokb⟩
  | @stop κ p Q ht htk hth' hpQ =>
    refine ⟨_, Step.stop (hs.trans ht) (htok.trans htk) ((hth hsa).trans hth') hpQ, ?_⟩
    rw [htbl, ← Tbl.thSet_thIns hsa]
    exact hc.dropTok (hc.dropThr (hc.tbl _ hR (FMap.val_insert_of_ne _ hsa.symm _)) hok) hok
  | @stopRest κ p r' Q ht htk hpQ hth' hr =>
    obtain ⟨r'', hr'', hR'⟩ := hrest _ _ _ ht hr
    exact ⟨_, Step.stopRest (hs.trans ht) (htok.trans htk) hpQ ((hth hsa).trans hth') hr'',
      hc.dropTok hR' hok⟩
  | ret ht => exact ⟨_, Step.ret (hs.trans ht), hc.putOut _ _ (hc.dropThr hR hok) hok⟩
  | @join b κ p pq p' T' ht hact =>
    obtain ⟨Q', p₀, hj, -⟩ := hact.join_inv
    have hne := hnj _ _ _ _ _ ht hj
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hne (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.join (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩
  | @detach b κ p p' T' ht hact =>
    obtain ⟨Q', e, hj, -⟩ := hact.detach_inv
    have hne := hnd _ _ _ _ _ ht hj
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hne (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.detach (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.newlock (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.acquire (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.release (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.destroy (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR hea) hok⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_carry_ren {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop} {a : 𝔸}
    {o : Option (Fml × ThrE (Part 𝔸 W Fml))} (hc : CarriesTh R ok a o)
    {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s s' : 𝔸} {B N : Finset 𝔸}
    (hmv : ∀ {σ τ : Cfg 𝔸 S W Fml X} (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      R σ τ → R (σ.setThr s c p) (τ.setThr s' c p))
    (h : Step M sem σ g s B N σ') (hR : R σ τ)
    (htbl : τ.toTbl = σ.toTbl.thSet a o) (hB : a ∉ B)
    (hnh : ∀ c p, σ.pool.val s = some (c, p) → p.2.1.val a = none)
    (hs : τ.pool.val s' = σ.pool.val s)
    (hret : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p))
    (hstop : ∀ κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hwhole : ∀ z, BigJoin (σ.part g) σ.slots z → ∃ z', BigJoin (τ.part g') τ.slots z' ∧
      z'.1 = z.1 ∧ ∀ b ∈ B, b ∉ z.2.2.2.dom → b ∉ z'.2.2.2.dom)
    (hfork : ∀ b, B = {b} → b ∉ σ.pool.dom → b ∉ σ.out.dom →
      b ∉ τ.pool.dom ∧ b ∉ τ.out.dom ∧ ok b) :
    ∃ τ', Step M sem τ g' s' B N τ' ∧ R σ' τ' := by
  have hno : ∀ {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} {b : 𝔸} {Q : Fml},
      σ.pool.val s = some (c, p) → Join p₀ (hdl W b Q) p → b ≠ a := by
    rintro c p p₀ b Q ht hj rfl
    have h1 : p.2.1.val b = some ⟨Q⟩ := hdl_sub ⟨p₀, hj⟩
    rw [hnh _ _ ht] at h1
    cases h1
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    have hts : Slot.thr s ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
    have hz : BigJoin (σ.part g) σ.slots z₀ := by
      have h1 := BigJoin.put (Finset.notMem_erase _ _) he
        (show Join (σ.part g (.thr s)) e z₀ by rw [Cfg.part_thr_of ht]; exact hpe)
      rwa [Finset.insert_erase hts, Function.update_eq_self] at h1
    obtain ⟨z', hz', ez, -⟩ := hwhole z₀ hz
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hz' (hs.trans ht)
    have ee : e'.1 = e.1 := by
      have h1 : Join p.1 e'.1 z₀.1 := ez ▸ hpe'.1
      exact join_cancel (join_comm h1) (join_comm hpe.1)
    rw [← ez]
    exact ⟨_, Step.base (hs.trans ht) he' hpe' (by rw [ez]; exact hact) (by rw [ee]; exact hj'),
      hmv _ _ hR⟩
  | @fork P Q κ p pc pp pp' z b T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨hap', hao', hokb⟩ := hfork b rfl hap hao
    obtain ⟨z', hz', -, hrun⟩ := hwhole z hz
    have hba : b ≠ a := fun e => hB (e ▸ Finset.mem_singleton_self b)
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hba (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.fork (hs.trans ht) hP hpc hsplit hap' hao' hact' hz'
        (hrun b (Finset.mem_singleton_self b) haz),
      hc.setTok Q (hmv _ _ (hc.tbl T' (hc.setThr _ _ hR hokb) hea)) hokb⟩
  | stop ht _ _ _ => exact (hstop _ _ ht).elim
  | stopRest ht _ _ _ _ => exact (hstop _ _ ht).elim
  | ret ht => exact (hret _ _ ht).elim
  | @join b κ p pq p' T' ht hact =>
    obtain ⟨Q', p₀, hj, -⟩ := hact.join_inv
    have hne := hno ht hj
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hne (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.join (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩
  | @detach b κ p p' T' ht hact =>
    obtain ⟨Q', e, hj, -⟩ := hact.detach_inv
    have hne := hno ht hj
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => hne (Option.some.inj e)) o
    rw [← htbl] at hact'
    exact ⟨_, Step.detach (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.newlock (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.acquire (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.release (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨hact', hea⟩ := hact.thSet (a := a) (fun e => nomatch e) o
    rw [← htbl] at hact'
    exact ⟨_, Step.destroy (hs.trans ht) hact', hmv _ _ (hc.tbl T' hR hea)⟩

end Pool

end SSA
