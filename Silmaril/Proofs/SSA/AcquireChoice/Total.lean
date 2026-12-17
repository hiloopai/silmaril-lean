module

public import Silmaril.SSA.AcquireChoice.Defs
public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead.Thms

/-!
# Total safety and held levels through arbitrary forks

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

section Strong

open SC.Pool (ThrPost GoodCl)

variable {D D' : Finset ℕ} {t : ℕ} {c : Code} {p : Resource} {m : WithTop ℕ} {O : Finset ℕ}
  {Q : PostT ℕ World Formula Unit} {Sp : PostP ℕ World Formula} {σ τ : Config}

/-- The principal and child posts are all independent of the reservation. -/
def Fixed (Q : PostT ℕ World Formula Unit) (Sp : PostP ℕ World Formula) : Prop :=
  (∀ O U V, Q O U = Q O V) ∧ ∀ O U V, Sp O U = Sp O V

/-- Track held levels and retain the ceiling in every successor except a fresh child. A single-
thread update will rule out the fork alternative. -/
def successor (c : Code) (m : WithTop ℕ) : SafeRelDT ℕ actions World Formula Unit :=
  fun Q Sp D r p m' O => machine.SafeDTotRev True sem lvl Q Sp D r p m' O ∧
    HeldInv lvl p O ∧ Fixed Q Sp ∧
      (m' = m ∨ ∃ U V : Formula, ∃ κ, c = Tree.node ⟨.inr .fork, (U, V)⟩ κ)

theorem strong_step (hs : machine.SafeDTotRev True sem lvl Q Sp D c p m O)
    (inv : HeldInv lvl p O) (fixed : Fixed Q Sp) :
    machine.SafeDTFRev True sem lvl (successor c m) Q Sp D c p m O := by
  have h := hs.unfold
  refine ⟨h.sup, h.bot, h.ret, h.stop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v κ eq g w j
    obtain ⟨ok, nb, next⟩ := h.base k v κ eq g w j
    refine ⟨ok, nb, fun B b w' act fresh => ?_⟩
    obtain ⟨a, ja, done⟩ := next B b w' act fresh
    exact ⟨a, ja, done, inv, fixed, .inl rfl⟩
  · intro U V κ eq
    obtain ⟨pr, pc, pp, hc, j, nh, next⟩ := h.fork U V κ eq
    refine ⟨pr, pc, pp, hc, j, nh, fun a ha => ?_⟩
    refine ⟨⟨(next a ha).1, (nh trivial).heldInv, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      .inr ⟨U, V, κ, eq⟩⟩, fun v jv => ?_⟩
    exact ⟨(next a ha).2 v jv, HeldInv.of_le
      ((heldLe_of_join_noHeld jv noHeld_hdl).trans (HeldLe.of_join_right j)) inv, fixed, .inl rfl⟩
  · intro a κ eq
    obtain ⟨U, u, j, hb, next⟩ := h.join a κ eq
    refine ⟨U, u, j, hb, fun r hr v jv => ?_⟩
    exact ⟨next r hr v jv, HeldInv.of_le
      ((heldLe_of_join_noHeld jv (noHeld _ _ hr)).trans (HeldLe.of_join_left j)) inv, fixed, .inl rfl⟩
  · intro a κ eq
    obtain ⟨U, u, j, he, done⟩ := h.detach a κ eq
    exact ⟨U, u, j, he, done, HeldInv.of_le (HeldLe.of_join_left j) inv, fixed, .inl rfl⟩
  · intro U κ eq
    obtain ⟨pr, r, u, hr, j, nh, next⟩ := h.newlock U κ eq
    refine ⟨pr, r, u, hr, j, nh, fun a ha v jv => ?_⟩
    exact ⟨next a ha v jv, HeldInv.of_le
      ((heldLe_of_join_noHeld jv (noHeld_cell_iff.mpr rfl)).trans (HeldLe.of_join_right j))
      inv, fixed, .inl rfl⟩
  · intro l κ eq
    obtain ⟨cl, u, hh, j, hb, next⟩ := h.acquire l κ eq
    refine ⟨cl, u, hh, j, hb, fun r hr a v ja jv => ?_⟩
    exact ⟨next r hr a v ja jv, HeldInv.of_le (heldLe_of_join_noHeld jv (noHeld _ _ hr))
      (inv.acquire j ja (hb trivial).2), fixed, .inl rfl⟩
  · intro l κ eq
    obtain ⟨cl, u, r, a, hh, pr, j, hr, ja, nh, next⟩ := h.release l κ eq
    exact ⟨cl, u, r, a, hh, pr, j, hr, ja, nh, fun v jv =>
      ⟨next v jv, inv.release j hh (Sub.of_join_right ja) jv, fixed, .inl rfl⟩⟩
  · intro l κ eq
    obtain ⟨U, u, j, next⟩ := h.destroy l κ eq
    exact ⟨U, u, j, fun r hr v jv => ⟨next r hr v jv, HeldInv.of_le
      ((heldLe_of_join_noHeld jv (noHeld _ _ hr)).trans (HeldLe.of_join_left j)) inv, fixed, .inl rfl⟩⟩

def Live (D : Finset ℕ) (o : Option Formula) (c : Code) (p : Resource) : Prop :=
  ∃ Q Sp K m O, K ⊆ D ∧ Fixed Q Sp ∧ ThrPost sem lvl o Q Sp m ∧ HeldInv lvl p O ∧
    machine.SafeDTotRev True sem lvl Q Sp K c p m O

/-- Track ordinary totality as well as the hereditary invariant. The former gives a real node
unfolding. The latter accounts for all table entries and all stored parts. -/
structure Ready (D : Finset ℕ) (σ : Config) : Prop where
  live : ∀ t c p, σ.pool.val t = some (c, p) → Live D (σ.tok.val t) c p
  cl : ∃ Rk, GoodCl machine sem lvl D σ Rk

theorem Live.mono {o} (h : Live D o c p) (sub : D ⊆ D') : Live D' o c p := by
  obtain ⟨Q, Sp, K, m, O, hK, h⟩ := h
  exact ⟨Q, Sp, K, m, O, hK.trans sub, h⟩

theorem Ready.mono (h : Ready D σ) (sub : D ⊆ D') : Ready D' σ :=
  ⟨fun t c p ht => (h.live t c p ht).mono sub, h.cl.imp fun _ hg => hg.mono sub⟩

theorem Fixed.cl (hf : Fixed Q Sp) (hs : machine.SafeDTotRev True sem lvl Q Sp D c p m O) :
    SC.Pool.TotCl machine sem lvl Q Sp D c p m O :=
  SC.Pool.TotCl.of_safeDTot (fun L U V _ => (hf.1 L U V).subset)
    (fun L U V _ => (hf.2 L U V).subset) hs

/-- Preserve the successor thread invariant by token-aware classification. To transport the table
invariant, put all continuations at the common hereditary stage and use its successor for the
pool before the step. -/
theorem Ready.step (h : Ready D σ) {g z : Resource} {B N : Finset ℕ}
    (fit : FitsAt sem σ g z) (st : Step machine sem σ g t B N τ) (hd : Disjoint B D) :
    Ready (D ∪ N) τ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  obtain ⟨Q, Sp, K, m, O, hK, fix, hp, inv, total⟩ := h.live t c p ht
  have hf := strong_step total inv fix
  have sub : K ∪ N ⊆ D ∪ N := Finset.union_subset_union hK subset_rfl
  constructor
  · intro u v r hu
    have old := (h.mono (D' := D ∪ N) Finset.subset_union_left).live u v r
    rcases SC.Pool.Step.safeDTF_tok st hf ht fit (hd.mono_right hK) with
      ⟨pool, tok⟩ | ⟨c', p', K', m', O', hsub, pool, tok, hs, hi', f', he⟩ |
      ⟨a, cc, pc, c', p', U, ha, hsub, pool, tok, hc, hs⟩
    · have ne : u ≠ t := by rintro rfl; simp [pool, FMap.val_erase_self] at hu
      rw [tok u ne]
      rw [pool, FMap.val_erase_of_ne _ ne] at hu
      exact old hu
    · rw [pool] at hu
      rw [tok]
      by_cases eq : u = t
      · subst u
        rw [FMap.val_insert_self] at hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
        rcases he with he | ⟨U, V, κ, eq⟩
        · subst m'; exact ⟨_, _, _, _, _, hsub.trans sub, f', hp, hi', hs⟩
        · rw [eq] at ht
          obtain ⟨_, _, _, _, a, _, _, _, _, _, _, ha, _, _, _, _, hh⟩ := st.fork_inv ht
          have mem : a ∈ τ.pool.dom := by
            rw [hh]
            change a ∈ ((σ.pool.insert a _).insert t _).dom
            simp [FMap.dom_insert]
          rw [pool, FMap.dom_insert, Finset.insert_eq_of_mem st.mem_pool] at mem
          exact (ha mem).elim
      rw [FMap.val_insert_of_ne _ eq] at hu
      exact old hu
    · have ne : t ≠ a := by rintro rfl; exact ha st.mem_pool
      rw [pool] at hu
      rw [tok]
      by_cases eq : u = t
      · subst u
        rw [FMap.val_insert_self] at hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
        rw [FMap.val_insert_of_ne _ ne]
        exact ⟨_, _, _, _, _, hsub.trans sub, fix, hp, hs.2.1, hs.1⟩
      rw [FMap.val_insert_of_ne _ eq] at hu
      by_cases child : u = a
      · subst u
        rw [FMap.val_insert_self] at hu ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
        refine ⟨_, _, _, _, _, hsub.trans sub, hc.2.2.1, ?_, hc.2.1, hc.1⟩
        exact ⟨fun _ _ _ h => h.elim, fun _ _ _ h => ⟨h.2 trivial, U, rfl, h.1⟩,
          fun _ eq => by rw [← Option.some.inj eq]⟩
      rw [FMap.val_insert_of_ne _ child] at hu ⊢
      exact old hu
  · obtain ⟨rk, hg⟩ := h.cl
    obtain ⟨β, hβ⟩ := SC.Pool.totCl_stage machine sem lvl Unit
    let α := Order.succ β
    have hlt : β < α := Order.lt_succ β
    have hall : GoodCl machine sem lvl D σ (fun _ => α) := by
      refine ⟨?_, hg.run, hg.free, hg.stopped, hg.out, hg.rest⟩
      intro j u r hj
      obtain ⟨A, L, U, n, J, hu, fx, post', iv, hs⟩ := h.live j u r hj
      exact ⟨A, L, U, n, J, hu, (hβ _ _ _ _ _ _ _ (fx.cl hs)).mono_rank hlt.le, iv, post'⟩
    have step' := hf.mono (R' := SC.Pool.TotClO machine sem lvl β)
      (fun _ _ _ _ _ _ _ h => hβ _ _ _ _ _ _ _ (h.2.2.1.cl h.1))
    obtain ⟨rk', hg', _⟩ := hall.step fit st hd ht hK hlt step' inv hp
    exact ⟨rk', hg'⟩

end Strong

end
end SSA.Pool.AcquireChoice.Proofs
