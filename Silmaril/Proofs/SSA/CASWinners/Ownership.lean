module

public import Silmaril.SSA.CASWinners.Ownership.Defs

public section
namespace SSA.CASWinners.Proofs

open Nom RAV RAV.Atomic SepAlg CASOutcomes
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {V U : RA.View A} {h : Hist A} {m : Mem A}

theorem owns_of_good {X : Type} [Nominal A X]
    {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
    {g z p : APart A Fam Fml} {D : Finset A} {σ : St A (Atomic.asig A) X}
    {vs : Views A} {d : WData A (Atomic.asig A) (CMem A Fam) Fml X} {i : Thr A}
    (good : Protocols.AGood sem app Qm Spm g D σ vs m d z) (hi : i ∈ σ.threads)
    (sub : Sub p (d.pt i)) (pre : p ∈ vstar (atTok Fml q l Q) J (vs.view i)) :
    Owns sem app Q J q l (vs.view i) m := by
  obtain ⟨Gx, rest, jt⟩ := good.prod.take (thr_mem_wslots.2 hi)
  obtain ⟨G, _, jx⟩ := rest.take (i := WSlot.ext) (by simp)
  obtain ⟨f, jf⟩ := sub
  obtain ⟨total, h, j⟩ := join_assoc (join_comm jf) jt
  obtain ⟨r, _, k⟩ := join_assoc jx (join_comm h)
  exact ⟨p, d.x, r, total, z, pre, good.ext, k, j, good.mem⟩

theorem held_of_compatible (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {r s p : APart A Fam Fml} {v : Val A} (own : r ∈ J V)
    (dep : s ∈ sem (app Q v) U) (j : Join r s p) : v = .num 1 := by
  by_cases free : v = .num 0
  · rw [free, L.free] at dep
    exact (ex (V ⊔ U) _ _ _ (L.mono mono _ _ (RA.View.le_sup_left V U) own)
      (L.mono mono _ _ (RA.View.le_sup_right V U) dep) j).elim
  by_contra notHeld
  rw [L.other v free notHeld U] at dep
  exact dep

theorem owner_history (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V m) :
    ∃ h : Hist A, m.val l = some ⟨h⟩ ∧ h.Chain ∧ h.firstTs ≤ V.ts l ∧ h.lastVal = .num 1 ∧
      ∀ t e, h.msg t = some e → e.1 = .num 0 ∨ e.1 = .num 1 := by
  obtain ⟨p, x, G, Gx, z, ⟨a, r, jar, ⟨c, _, fam, seen, rfl⟩, hr⟩, inv, jx, jp, rfl⟩ := own
  obtain ⟨_, _, h, ρ, _, _, _, _, _, _, _, _, ok, ts, _, loc, _, jr, _⟩ :=
    inv.at jx jp ⟨r, join_comm jar⟩
  rw [fam] at ok
  obtain ⟨s, j, _⟩ := join_assoc jar jr
  refine ⟨h, loc, ok.chain, ts ▸ seen, held_of_compatible L mono ex hr ok.last j, ?_⟩
  intro t e he
  obtain ⟨W, b, hb⟩ := ok.sat t e he
  by_cases free : e.1 = .num 0
  · exact .inl free
  right
  by_contra other
  rw [L.other _ free other] at hb
  exact hb

theorem owner_unlock (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V m) (loc : m.val l = some ⟨h⟩) :
    (∃ U m', Step l (.num 1) (.num 0) V m (.inr .unit) U m') ∧
    (MustWrite l (.num 1) (.num 0) V m ↔ ∀ t P, h.msg t = some (.num 0, P) → t < V.ts l) := by
  obtain ⟨H, e, hc, seen, last, bits⟩ := owner_history L mono ex own
  have eq := congrArg Excl.val (Option.some.inj (e.symm.trans loc))
  change H = h at eq
  subst H
  refine ⟨⟨_, _, (success_iff loc hc).2 ⟨seen, last, rfl, rfl⟩⟩, ?_⟩
  rw [mustWrite_iff loc hc]
  constructor
  · exact fun all t P msg => all.2.2 t _ msg (by simp)
  · intro cutoff
    refine ⟨seen, last, ?_⟩
    intro t ⟨v, P⟩ msg ne
    have zero : v = .num 0 := (bits _ _ msg).resolve_right ne
    exact cutoff t P (zero ▸ msg)

theorem kept_past (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {H : Hist A} {n : ℕ} (suffix : Kept sem app Q J h H) (hp : Past h (.num 1) n) :
    Past H (.num 1) n := by
  induction suffix with
  | refl => exact hp
  | append _ holder deposit j ih =>
    rw [held_of_compatible L mono ex holder deposit j]
    exact ih.append le_rfl

theorem unlock_after_take (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ m₁ : Mem A} {H : Hist A} {W : RA.View A}
    (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : Step l (.num 0) (.num 1) W m₀ (.inr .unit) U m₁)
    (carry : U.ts l ≤ V.ts l) (own : Owns sem app Q J q l V m) (now : m.val l = some ⟨H⟩)
    (kept : ∀ h₁, m₁.val l = some ⟨h₁⟩ → Kept sem app Q J h₁ H) :
    MustWrite l (.num 1) (.num 0) V m := by
  obtain ⟨_, _, hu, hm⟩ := (success_iff e hc).1 take
  let h₁ := h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, U)
  have loc : m₁.val l = some ⟨h₁⟩ := by rw [hm, FMap.val_insert_self]
  have ht : h₁.lastTs ≤ V.ts l := by
    rw [show h₁.lastTs = h.lastTs + 1 from Hist.lastTs_add _ _ (Nat.lt_succ_self _)]
    rw [hu, casVw_ts_self] at carry
    exact (le_max_right _ _).trans carry
  have hp := past_of_last ht
  rw [show h₁.lastVal = .num 1 from Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)] at hp
  have bound := kept_past L mono ex (kept _ loc) hp
  exact (owner_unlock L mono ex own now).2.2 fun t P msg => bound t _ msg (by simp)

end SSA.CASWinners.Proofs
