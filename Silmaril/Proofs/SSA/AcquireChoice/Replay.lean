module

public import Silmaril.Proofs.SSA.AcquireChoice.Total
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Thms

/-!
# Replaying an internal step in the other world

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

section Shadow

variable {σ τ : Config} {k i t : ℕ} {D : Finset ℕ} {p q g z : Resource} {c : Code} {R : Formula}

theorem Ready.ok (h : Ready D σ) (ht : σ.pool.val t = some (c, p)) :
    ¬ ThrFault machine sem D c p (σ.tok.val t) := by
  obtain ⟨_, _, _, _, _, hk, _, hp, _, hs⟩ := h.live t c p ht
  exact fun bad => hs.safeD.not_thrFault (fun r ⟨O, hr⟩ => (hp.stop O _ r hr).2) (bad.mono hk)

theorem Ready.nofault (h : Ready D σ) : ¬ LFault machine sem D σ := by
  rintro ⟨_, _, _, ht, bad⟩; exact h.ok ht bad

theorem same_supp (hp : p ∈ sem R) (hq : q ∈ sem R) : supp (𝔸 := ℕ) p = supp q := by
  rcases R with _ | (_ | i)
  · rw [show p = q from hp.trans hq.symm]
  · rw [show p = q from hp.trans hq.symm]
  obtain ⟨b, rfl⟩ := hp
  obtain ⟨d, rfl⟩ := hq
  rw [supp_parcel, supp_parcel]

abbrev Knows (D : Finset ℕ) (σ : Config) (g : Resource) := Known (Observer g) D σ PUnit.unit

theorem fresh (kn : Knows D σ g) (hf : FitsAt sem σ g z) (hn : t ∉ D) :
    t ∉ σ.pool.dom ∧ t ∉ σ.out.dom ∧ σ.th.val t = none ∧ t ∉ z.2.2.2.dom := by
  obtain ⟨tbl, pool, out, _⟩ := Cfg.supports_iff.mp kn.pool
  have notmem {β : Type} [MulAction (FinPerm ℕ) β] {f : FMap ℕ β} (h : Supports (↑D : Set ℕ) f) :
      t ∉ f.dom := fun mem => hn (FMap.dom_subset_of_supports h mem)
  refine ⟨notmem pool, notmem out, ?_, ?_⟩
  · exact FMap.not_mem_dom_iff.mp (notmem (Tbl.supports_iff.mp tbl).2)
  · exact notmem (fun π fix => congrArg (fun v : Resource => v.2.2.2) (kn.supports_whole equivariant hf π fix))

def lockTag (e : Formula × LockE Resource) := (e.1, e.2.isHeld)

def jobTag (e : Formula × ThrE Resource) := (e.1, match e.2 with | .running => true | .stopped _ => false)

/-- Synchronize the trees and table states without identifying physical parts. The two fixed inner
entries deliberately differ. -/
structure Sync (i : ℕ) (σ τ : Config) : Prop where
  code : ∀ t, (σ.pool.val t).map Prod.fst = (τ.pool.val t).map Prod.fst
  locks : ∀ l ≠ i, (σ.lk.val l).map lockTag = (τ.lk.val l).map lockTag
  jobs : ∀ t, (σ.th.val t).map jobTag = (τ.th.val t).map jobTag
  src : σ.lk.val i = some (lo, .held)
  dst : τ.lk.val i = some (hi, .free emp)

theorem partner {α β : Type} {a b : Option (α × β)} {x y}
    (eq : a.map Prod.fst = b.map Prod.fst) (ha : a = some (x, y)) : ∃ v, b = some (x, v) := by
  rw [ha] at eq
  rcases b with _ | ⟨u, v⟩
  · cases eq
  · cases Option.some.inj eq; exact ⟨v, rfl⟩

theorem blank {α β : Type} {a b : Option α} {f : α → β}
    (eq : a.map f = b.map f) (ha : a = none) : b = none := by
  rw [ha] at eq; cases b <;> first | rfl | cases eq

theorem Sync.free (h : Sync i σ τ) {l} (e : σ.lk.val l = some (R, .free p)) :
    l ≠ i ∧ ∃ v, τ.lk.val l = some (R, .free v) := by
  have ne : l ≠ i := by rintro rfl; rw [h.src] at e; cases e
  refine ⟨ne, ?_⟩
  have eq := h.locks l ne
  rw [e] at eq
  rcases hx : τ.lk.val l with _ | ⟨U, _ | r⟩ <;> rw [hx] at eq
  all_goals cases eq
  exact ⟨_, rfl⟩

theorem Sync.taken (h : Sync i σ τ) {l} (ne : l ≠ i) (e : σ.lk.val l = some (R, .held)) :
    τ.lk.val l = some (R, .held) := by
  have eq := h.locks l ne
  rw [e] at eq
  rcases hx : τ.lk.val l with _ | ⟨U, _ | r⟩ <;> rw [hx] at eq <;> cases eq
  rfl

theorem Sync.done (h : Sync i σ τ) (e : σ.th.val t = some (R, .stopped p)) :
    ∃ v, τ.th.val t = some (R, .stopped v) := by
  have eq := h.jobs t
  rw [e] at eq
  rcases hx : τ.th.val t with _ | ⟨U, _ | r⟩ <;> rw [hx] at eq <;> cases eq
  exact ⟨_, rfl⟩

theorem Sync.running (h : Sync i σ τ) (e : σ.th.val t = some (R, .running)) :
    τ.th.val t = some (R, .running) := by
  have eq := h.jobs t
  rw [e] at eq
  rcases hx : τ.th.val t with _ | ⟨U, _ | r⟩ <;> rw [hx] at eq <;> cases eq
  rfl

theorem mapIns {A B : Type} (f : A → B) {r s : FMap ℕ A} {a b : A} {j t : ℕ}
    (eq : (r.val j).map f = (s.val j).map f) (he : f a = f b) :
    ((r.insert t a).val j).map f = ((s.insert t b).val j).map f := by
  by_cases ne : j = t
  · subst j; rw [FMap.val_insert_self, FMap.val_insert_self]; exact congrArg some he
  rw [FMap.val_insert_of_ne _ ne, FMap.val_insert_of_ne _ ne]; exact eq

theorem mapDel {A B : Type} (f : A → B) {r s : FMap ℕ A} {j t : ℕ}
    (eq : (r.val j).map f = (s.val j).map f) :
    ((r.erase t).val j).map f = ((s.erase t).val j).map f := by
  by_cases ne : j = t
  · subst j; rw [FMap.val_erase_self, FMap.val_erase_self]
  rw [FMap.val_erase_of_ne _ ne, FMap.val_erase_of_ne _ ne]; exact eq

namespace Sync

theorem set (h : Sync i σ τ) (t : ℕ) (c : Code) (p q : Resource) :
    Sync i (σ.setThr t c p) (τ.setThr t c q) :=
  ⟨fun j => mapIns _ (h.code j) rfl, h.locks, h.jobs, h.src, h.dst⟩

theorem drop (h : Sync i σ τ) (t : ℕ) : Sync i (σ.dropThr t) (τ.dropThr t) :=
  ⟨fun j => mapDel _ (h.code j), h.locks, h.jobs, h.src, h.dst⟩

theorem same (h : Sync i σ τ) {σ' τ' : Config} (s : σ'.pool = σ.pool) (u : τ'.pool = τ.pool)
    (v : σ'.toTbl = σ.toTbl) (w : τ'.toTbl = τ.toTbl) : Sync i σ' τ' := by
  constructor <;> simp only [s, u, v, w]
  · exact h.code
  · exact h.locks
  · exact h.jobs
  · exact h.src
  · exact h.dst

theorem putJob (h : Sync i σ τ) (t : ℕ) {a b} (eq : jobTag a = jobTag b) :
    Sync i (σ.withTbl (σ.thIns t a)) (τ.withTbl (τ.thIns t b)) :=
  ⟨h.code, h.locks, fun j => mapIns _ (h.jobs j) eq, h.src, h.dst⟩

theorem delJob (h : Sync i σ τ) (t : ℕ) :
    Sync i (σ.withTbl (σ.thDel t)) (τ.withTbl (τ.thDel t)) :=
  ⟨h.code, h.locks, fun j => mapDel _ (h.jobs j), h.src, h.dst⟩

theorem putLock (h : Sync i σ τ) {l : ℕ} (ne : l ≠ i) {a b} (eq : lockTag a = lockTag b) :
    Sync i (σ.withTbl (σ.lkIns l a)) (τ.withTbl (τ.lkIns l b)) :=
  ⟨h.code, fun j n => mapIns _ (h.locks j n) eq, h.jobs,
    (FMap.val_insert_of_ne _ ne.symm _).trans h.src, (FMap.val_insert_of_ne _ ne.symm _).trans h.dst⟩

theorem delLock (h : Sync i σ τ) {l : ℕ} (ne : l ≠ i) :
    Sync i (σ.withTbl (σ.lkDel l)) (τ.withTbl (τ.lkDel l)) :=
  ⟨h.code, fun j n => mapDel _ (h.locks j n), h.jobs,
    (FMap.val_erase_of_ne _ ne.symm).trans h.src, (FMap.val_erase_of_ne _ ne.symm).trans h.dst⟩

end Sync

end Shadow

section Replay

variable {σ τ σ' : Config} {i t : ℕ} {D B N : Finset ℕ} {g h x y : Resource}

def NoBase (σ : Config) (t : ℕ) : Prop :=
  ∀ (k : actions.Kind) (v : actions.Arg k) κ p, σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)

/-- Keep the actor, fresh names, learned names and whole heap. The low table rules out taking or
destroying the inner lock. A release there would force a held entry in the high table by total
safety. -/
theorem replay (sync : Sync i σ τ) (fit : FitsAt sem σ g x) (ft : FitsAt sem τ h y)
    (heap : x.1 = y.1) (kn : Knows D τ h) (ok : Ready D τ)
    (st : Step machine sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ τ' x' y', Step machine sem τ h t B N τ' ∧ FitsAt sem σ' g x' ∧ FitsAt sem τ' h y' ∧
      x'.1 = y'.1 ∧ Sync i σ' τ' := by
  have other (ns : NoBase σ t) (nt : NoBase τ t) {τ'} (s : Step machine sem τ h t B N τ')
      (syn : Sync i σ' τ') :
      ∃ τ' x' y', Step machine sem τ h t B N τ' ∧ FitsAt sem σ' g x' ∧ FitsAt sem τ' h y' ∧
        x'.1 = y'.1 ∧ Sync i σ' τ' := by
    obtain ⟨u, fu, eu⟩ := st.fitsAt_fst fit ns
    obtain ⟨v, fv, ev⟩ := s.fitsAt_fst ft nt
    exact ⟨τ', u, v, s, fu, fv, eu.trans (heap.trans ev.symm), syn⟩
  cases st with
  | @base k v κ p e z B b w' r ht he j act j' =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨rfl, fx⟩ := fitsAt_base fit ht he j j' (κ b)
    rw [heap] at act
    obtain ⟨r', step', fy⟩ := step_base ft hu (ok.ok hu) act hd
    rw [← heap] at step'
    exact ⟨_, _, _, step', fx, fy, rfl, sync.set t _ _ _⟩
  | @fork U V κ p pc pp pp' z a T' ht _ _ _ _ _ ha _ _ =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨_, _, rfl⟩ := ha.fork_inv
    obtain ⟨hap, hao, hath, haz⟩ := fresh kn ft (Finset.disjoint_singleton_left.mp hd)
    obtain ⟨uc, up, st'⟩ := step_fork ft hu (ok.ok hu) hap hao hath haz
    refine other (not_base_node ht) (not_base_node hu) st' ?_
    have e := ((sync.set a (κ (.inr .unit)) pc uc).putJob a (a := (V, .running))
      (b := (V, .running)) rfl).set t (κ (.inl a)) pp' up
    exact e.same rfl rfl rfl rfl
  | @stop κ p Q ht _ run _ =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    have hr := sync.running run
    have tok := (ok.cl.choose_spec.run t Q hr).2
    obtain ⟨U, hU, mem⟩ := not_thrFault_stop (ok.ok hu)
    obtain rfl := Option.some.inj (tok.symm.trans hU)
    refine other (not_base_node ht) (not_base_node hu) (Step.stop hu tok hr mem) ?_
    exact ((sync.putJob t (a := (Q, .stopped p)) (b := (Q, .stopped u)) rfl).drop t).same rfl rfl rfl rfl
  | stopRest ht _ _ hn _ =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨U, tok, mem⟩ := not_thrFault_stop (ok.ok hu)
    obtain ⟨_, st'⟩ := can_stopRest (M := machine) ft hu tok mem (blank (sync.jobs t) hn)
    exact other (not_base_node ht) (not_base_node hu) st' ((sync.drop t).same rfl rfl rfl rfl)
  | ret ht =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    exact other (not_base_ret ht) (not_base_ret hu) (Step.ret hu) ((sync.drop t).same rfl rfl rfl rfl)
  | @join a κ p pq p' T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨Q, _, _, hw, _, rfl⟩ := ha.join_inv
    obtain ⟨v, hv⟩ := sync.done hw
    obtain ⟨r, st'⟩ := step_join ft hu (ok.ok hu) hv
    rw [same_supp (ft.good.stopped _ _ _ hv) (fit.good.stopped _ _ _ hw)] at st'
    exact other (not_base_node ht) (not_base_node hu) st' ((sync.delJob a).set t _ _ _)
  | @detach a κ p p' T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨_, _, _, _, _, _, rfl⟩ := ha.detach_inv
    obtain ⟨r, st'⟩ := step_detach ft hu (ok.ok hu)
    exact other (not_base_node ht) (not_base_node hu) st' ((sync.delJob a).set t _ _ _)
  | @newlock R κ p r p' l T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨_, _, hn, _, _, _, rfl⟩ := ha.newlock_inv
    have ne : l ≠ i := by rintro rfl; rw [sync.src] at hn; cases hn
    obtain ⟨v, _, st'⟩ := step_newlock ft hu (ok.ok hu) (blank (sync.locks l ne) hn)
    exact other (not_base_node ht) (not_base_node hu) st'
      ((sync.putLock ne (a := (R, .free r)) (b := (R, .free v)) rfl).set t _ _ _)
  | @acquire l κ p r p' T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨cl, _, _, _, _, hl, _, _, rfl⟩ := ha.acquire_inv
    obtain ⟨ne, v, hv⟩ := sync.free hl
    obtain ⟨_, st'⟩ := step_acquire ft hu (ok.ok hu) hv
    rw [same_supp (ft.good.free _ _ _ hv) (fit.good.free _ _ _ hl)] at st'
    exact other (not_base_node ht) (not_base_node hu) st'
      ((sync.putLock ne (a := (cl.fml, .held)) (b := (cl.fml, .held)) rfl).set t _ _ _)
  | @release l κ p r p' T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨cl, _, _, _, _, hl, _, _, _, rfl⟩ := ha.release_inv
    obtain ⟨_, _, _, st'⟩ := step_release ft hu (ok.ok hu)
    obtain ⟨v, _, _, _, _, act, _⟩ := st'.release_inv hu
    obtain ⟨d, _, _, _, _, hv, _, _, _, rfl⟩ := act.release_inv
    have ne : l ≠ i := by rintro rfl; rw [sync.dst] at hv; cases congrArg Prod.snd (Option.some.inj hv)
    have eq := congrArg Prod.fst (Option.some.inj ((sync.taken ne hl).symm.trans hv))
    exact other (not_base_node ht) (not_base_node hu) (Step.release hu act)
      ((sync.putLock ne (a := (cl.fml, .free r)) (b := (d.fml, .free v))
        (congrArg (fun f => (f, false)) eq)).set t _ _ _)
  | @destroy l κ p r p' T' ht ha =>
    obtain ⟨u, hu⟩ := partner (sync.code t) ht
    obtain ⟨R, _, _, hl, _, rfl⟩ := ha.destroy_inv
    obtain ⟨ne, v, hv⟩ := sync.free hl
    obtain ⟨_, _, st'⟩ := step_destroy ft hu (ok.ok hu)
    obtain ⟨a, _, _, _, _, act, _⟩ := st'.destroy_inv hu
    obtain ⟨U, _, _, hu', _, rfl⟩ := act.destroy_inv
    obtain rfl : a = v := LockE.free.inj (congrArg Prod.snd (Option.some.inj (hu'.symm.trans hv)))
    have done := Step.destroy (M := machine) (g := h) hu act
    rw [same_supp (ft.good.free _ _ _ hv) (fit.good.free _ _ _ hl)] at done
    exact other (not_base_node ht) (not_base_node hu) done ((sync.delLock ne).set t _ _ _)

end Replay

end
end SSA.Pool.AcquireChoice.Proofs
