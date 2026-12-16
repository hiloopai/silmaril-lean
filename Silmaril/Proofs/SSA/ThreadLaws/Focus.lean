module

public import Silmaril.Proofs.SSA.ThreadLaws.Workers

/-! Either the parent or the child can execute the common scoped region. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E
open Silmaril.SSA.ThreadLaws

/-- The other branch is fixed during a matched step. -/
inductive Focus (C : Type) where
  | parent (child : Option C)
  | child (parent : C)

namespace Focus

variable {C L : Type}

def id (f : Focus C) (t a : 𝔸) : 𝔸 := match f with
  | .parent _ => t
  | .child _ => a

def kid (f : Focus C) (c : C) : Option C := match f with
  | .parent x => x
  | .child _ => some c

def main (f : Focus C) (c : C) : C := match f with
  | .parent _ => c
  | .child x => x

def pick (f : Focus C) (x y : L) : L := match f with
  | .parent _ => x
  | .child _ => y

end Focus

variable {f : Focus (Tree (thrSigF 𝔸 Fml S).R X)} {x y : Part 𝔸 W Fml}
  {u v : Cfg 𝔸 S W Fml X}

abbrev Matched (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t a : 𝔸) (Q : Fml) (f : Focus Thread)
    (d e : Thread) (x y p : Resource) (D : Finset 𝔸) (σ τ : PoolCfg) (q : E.Q) : Prop :=
  Pair M sem E t a Q (f.kid d) (f.main d) e (f.pick y x) (f.pick x y) p D σ τ q

local notation "shape" => Layout t a Q (f.kid d) (f.main d) e (f.pick y x) (f.pick x y) p

variable (h : Matched M sem E t a Q f d e x y p D σ τ q)

include h in
theorem Matched.active : τ.pool.val (f.id t a) = some (d, x) := by
  cases f with
  | parent _ => exact h.parent
  | child _ =>
    rw [h.layout.2]
    exact (FMap.val_insert_of_ne _ (Finset.ne_of_mem_erase h.tid).symm _).trans (FMap.val_insert_self _ _ _)

include h in
theorem Matched.joined : Span x y p (hdl W a Q) := by
  cases f with
  | parent _ => exact h.span
  | child _ => exact h.span.swap

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem layout_set (hr : shape u v) (hne : t ≠ a) (d' e' : Thread) (x' p' : Resource) :
    Layout t a Q (f.kid d') (f.main d') e' (f.pick y x') (f.pick x' y) p'
      (u.setThr t e' p') (v.setThr (f.id t a) d' x') := by
  obtain ⟨_, rfl⟩ := hr
  refine ⟨FMap.val_insert_self _ _ _, ?_⟩
  cases f with
  | parent c =>
    cases c <;> simp [Focus.id, Focus.main, Focus.kid, Focus.pick, extend, park,
      Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.insert_insert, FMap.insert_insert_mid]
  | child b =>
    simp only [Focus.id, Focus.main, Focus.kid, Focus.pick, extend, park, Cfg.setThr,
      Cfg.setTok, Cfg.withTbl, FMap.insert_insert_mid]
    rw [FMap.insert_comm _ hne]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem two_slots {i j : Slot 𝔸} (hf : Fits sem σ g) (hi : i ∈ σ.slots) (hj : j ∈ σ.slots)
    (hn : i ≠ j) (hx : σ.part g i = x) (hy : σ.part g j = y) : ∃ z, Join x y z := by
  obtain ⟨_, hz⟩ := hf
  obtain ⟨_, _, _, h₂, _, h₁⟩ := BigJoin.take2 hi hj hn hz.prod
  rw [hx] at h₁
  rw [hy] at h₂
  obtain ⟨w, hw, _⟩ := join_assoc' h₁ h₂
  exact ⟨w, hw⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem layout_frame (hr : Layout t a Q c d e pc pp p σ τ) (hne : t ≠ a)
    (hf : Fits sem τ g) : ∃ z, Join pp pc z := by
  have ht : τ.pool.val t = some (d, pp) := by rw [hr.2]; cases c <;> exact FMap.val_insert_self _ _ _
  have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  cases c with
  | none =>
    have he : τ.th.val a = some (Q, .stopped pc) := by rw [hr.2]; exact FMap.val_insert_self _ _ _
    exact two_slots hf hi (Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some he))
      (by simp) (Cfg.part_thr_of ht) (Cfg.part_ent_of he)
  | some b =>
    have hc : τ.pool.val a = some (b, pc) := by
      rw [hr.2]; exact (FMap.val_insert_of_ne _ hne.symm _).trans (FMap.val_insert_self _ _ _)
    exact two_slots hf hi (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hc))
      (by simpa using hne) (Cfg.part_thr_of ht) (Cfg.part_thr_of hc)

variable (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)

include h hW hI in
theorem Matched.up : Workers M sem E D q σ τ t (f.id t a) p x (hdl W a Q) y shape t a
    (some (Q, entry (f.kid d) (f.pick y x))) := by
  obtain ⟨_, hf⟩ := h.left.fits
  refine ⟨carry_layout, h.layout, h.table, h.name, Finset.mem_of_mem_erase h.tid, h.joined.symm,
    .inl rfl, h.large, h.right, ⟨_, _, hf, h.fits hf, rfl⟩, .inl h.small, ?_⟩
  intro ρ ξ b p' B N _ hs hd
  have hk := smaller_step hW hI h.small hs (Finset.disjoint_right.mp hd h.name)
  have ht : (ρ.setThr t b p').pool.val t = some (b, p') := FMap.val_insert_self _ _ _
  exact ⟨_, join_hdl_of_not_mem Q (fun hm => Finset.notMem_erase _ _
    (handle_dom (Cfg.supports_thr hk.pool ht).2.2 hm))⟩

include h in
theorem Matched.down : Workers M sem E D q τ σ (f.id t a) t x p y (hdl W a Q)
    (fun v u => shape u v) t a none := by
  obtain ⟨_, hf⟩ := h.left.fits
  refine ⟨carry_back, h.layout, h.back, h.name, Finset.mem_of_mem_erase h.tid, h.joined,
    .inr rfl, h.known, h.left, ⟨_, _, h.fits hf, hf, rfl⟩, .inr h.small, ?_⟩
  intro ρ ξ b x' B N hr hs _
  have hn := Finset.ne_of_mem_erase h.tid
  obtain ⟨z, hz⟩ := layout_frame (layout_set hr hn b e x' p) hn (hs.fits h.right.fits)
  cases f with
  | parent _ => exact ⟨z, hz⟩
  | child _ => exact ⟨z, join_comm hz⟩

variable {Y : Type} {b : Tree (thrSigF 𝔸 Fml S).R Y} {k l : Y → Tree (thrSigF 𝔸 Fml S).R X}

include hW hI in
theorem match_up (h : Matched M sem E t a Q f (Tree.bind b k) (Tree.bind b l) x y p D σ τ q)
    (hb : Scoped b) (hbot : b ≠ ⊥) (hret : ∀ y, b ≠ Tree.ret y)
    (hs : Step M sem σ (E.part q) t B N u) (hd : Disjoint B D) :
    ∃ b' x' p' v, Scoped b' ∧ Step M sem τ (E.part q) (f.id t a) B N v ∧
      Matched M sem E t a Q f (Tree.bind b' k) (Tree.bind b' l) x' y p' (D ∪ N) u v q := by
  obtain ⟨b', ρ, ξ, p', x', hb', hr, hj, rfl, hv⟩ :=
    (h.up hW hI).follow (scoped_form hb) hbot hret h.layout.1 h.active hs hd
  refine ⟨b', x', p', _, hb', hv, h.advance hW hI hs hv hd
    (layout_set hr (Finset.ne_of_mem_erase h.tid) _ _ _ _) ?_⟩
  cases f with
  | parent _ => exact hj.symm
  | child _ => exact hj.symm.swap

include hW hI in
theorem match_down (h : Matched M sem E t a Q f (Tree.bind b k) (Tree.bind b l) x y p D σ τ q)
    (hb : Scoped b) (hbot : b ≠ ⊥) (hret : ∀ y, b ≠ Tree.ret y)
    (hs : Step M sem τ (E.part q) (f.id t a) B N v) (hd : Disjoint B D) :
    ∃ b' x' p' u, Scoped b' ∧ Step M sem σ (E.part q) t B N u ∧
      Matched M sem E t a Q f (Tree.bind b' k) (Tree.bind b' l) x' y p' (D ∪ N) u v q := by
  obtain ⟨b', ξ, ρ, x', p', hb', hr, hj, rfl, hu⟩ :=
    h.down.follow (scoped_form hb) hbot hret h.active h.layout.1 hs hd
  refine ⟨b', x', p', _, hb', hu, h.advance hW hI hu hs hd
    (layout_set hr (Finset.ne_of_mem_erase h.tid) _ _ _ _) ?_⟩
  cases f with
  | parent _ => exact hj
  | child _ => exact hj.swap

end SSA.Pool.ThreadLaws
