module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Cerberus.Bmc.CoreDirectData.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Correctness

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreVariadic

open Silmaril.Cerberus
open Core Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec
open Silmaril.Cerberus.Bmc.CoreVariadic

variable {M : MemoryModel} {σ a : Type}

private theorem walk_direct_pair_at (bs : BoolKeys) (inputs : Bmc.CoreDirectData.InputKeys) (env : Bmc.CoreDirectData.Taints)
    (s : Sym) (p : Path) (ann pann : List Annot) (x y : E M a) (mode : SeqMode)
    (hc : Bmc.CoreDirectData.Clean inputs env) (hl : Bmc.CoreDirectData.Link inputs s x y) :
    let src := pathId (child p 0)
    let dst := pathId (child p 1)
    let next := Bmc.CoreDirectData.bindLoad env s src
    walkDirectAt bs env p (.mk ann (Bmc.CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) =
      some (next, [(src, dst)]) ∧ Bmc.CoreDirectData.Clean inputs next := by
  obtain ⟨he, hn⟩ := Bmc.CoreDirectData.pair_taint inputs env s x y (pathId (child p 0)) (pathId (child p 1)) hc hl
  refine ⟨?_, hn⟩
  cases mode <;> rw [Bmc.CoreDirectData.seqNode, walkDirectAt] <;> simp [walkPair, he, Bmc.CoreDirectData.candidates]

theorem walk_direct_pair (inputs : Bmc.CoreDirectData.InputKeys) (env : Bmc.CoreDirectData.Taints)
    (s : Sym) (p : Path) (ann pann : List Annot) (x y : E M a) (mode : SeqMode)
    (hc : Bmc.CoreDirectData.Clean inputs env) (hl : Bmc.CoreDirectData.Link inputs s x y) :
    let src := pathId (child p 0)
    let dst := pathId (child p 1)
    let next := Bmc.CoreDirectData.bindLoad env s src
    walkDirect env p (.mk ann (Bmc.CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) =
      some (next, [(src, dst)]) ∧ Bmc.CoreDirectData.Clean inputs next :=
  walk_direct_pair_at [] inputs env s p ann pann x y mode hc hl

private theorem guard_clean {bs : BoolKeys} {env : Bmc.CoreDirectData.Taints} (hc : BoolClean bs env)
    (rhs : Pexpr M BaseType Sym) : guardClean bs env rhs = guardScope bs rhs := by
  unfold guardClean
  rw [List.filter_eq_self.mpr (fun k hk => by simp [hc k hk])]

theorem closed_walk_exact_at {inputs : Bmc.CoreDirectData.InputKeys} {bs : BoolKeys}
    {p : Path} {e : E M a} {ds : Edges} (h : ClosedAt inputs bs p e ds)
    (env : Bmc.CoreDirectData.Taints) (hc : Bmc.CoreDirectData.Clean inputs env) (hb : BoolClean bs env) :
    ∃ last, walkDirectAt bs env p e = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last ∧ BoolClean bs last := by
  refine ClosedAt.rec
    (motive_1 := fun bs p e ds _ => ∀ env, Bmc.CoreDirectData.Clean inputs env → BoolClean bs env →
      ∃ last, walkDirectAt bs env p e = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last ∧ BoolClean bs last)
    (motive_2 := fun bs p i xs ds _ => ∀ env, Bmc.CoreDirectData.Clean inputs env → BoolClean bs env →
      ∃ last, walkDirectArmsAt bs env p i xs = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last ∧ BoolClean bs last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h env hc hb
  · intros; exact ⟨_, by rw [walkDirectAt], ‹_›, ‹_›⟩
  · intros; exact ⟨_, by rw [walkDirectAt], ‹_›, ‹_›⟩
  · intro bs p ann pann ty x y l r mode _ _ ihl ihr env hc hb
    obtain ⟨next, hl, hn, hbn⟩ := ihl env hc hb
    obtain ⟨last, hr, hlast, hbl⟩ := ihr next hn hbn
    refine ⟨last, ?_, hlast, hbl⟩
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, walkDirectAt] <;> simp [hl, hr]
  · intro bs p ann pann s x y mode hl hs env hc hb
    obtain ⟨hw, hn⟩ := walk_direct_pair_at bs inputs env s p ann pann x y mode hc hl
    exact ⟨_, hw, hn, fun k hk => by
      have hne : k ≠ s.key := fun he => hs (he ▸ hk)
      simp [Bmc.CoreDirectData.bindLoad, hne, hb k hk]⟩
  · intro bs p ann c x y l r ht _ _ ihl ihr env hc hb
    obtain ⟨next, hl, hn, hbn⟩ := ihl env hc hb
    obtain ⟨last, hr, hlast, hbl⟩ := ihr next hn hbn
    exact ⟨last, by rw [walkDirectAt, guard_clean hb]; simp [ht, hl, hr], hlast, hbl⟩
  · intro bs p ann pann s rhs x ds _ ht _ ih env hc hb
    have hnew : BoolClean (s.key :: bs) (clearTaint env s) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [clearTaint]
      · simp [clearTaint, hb k hk]
    have hcn : Bmc.CoreDirectData.Clean inputs (clearTaint env s) := by
      intro k hk
      simp [clearTaint, hc k hk]
    obtain ⟨last, hw, hlast, hbl⟩ := ih (clearTaint env s) hcn hnew
    exact ⟨last, by rw [walkDirectAt, guard_clean hb]; simp [ht, hw], hlast,
      fun k hk => hbl k (List.mem_cons_of_mem _ hk)⟩
  · intro bs p ann x ds _ ih env hc hb
    obtain ⟨last, hw, hlast, hbl⟩ := ih env hc hb
    exact ⟨last, by rw [walkDirectAt]; exact hw, hlast, hbl⟩
  · intro bs p ann xs ds _ _ ih env hc hb
    obtain ⟨last, hw, hlast, hbl⟩ := ih env hc hb
    exact ⟨last, by rw [walkDirectAt]; exact hw, hlast, hbl⟩
  · intros; exact ⟨_, by rw [walkDirectArmsAt], ‹_›, ‹_›⟩
  · intro bs p i x xs l r _ _ ihl ihr env hc hb
    obtain ⟨next, hl, hn, hbn⟩ := ihl env hc hb
    obtain ⟨last, hr, hlast, hbl⟩ := ihr next hn hbn
    exact ⟨last, by rw [walkDirectArmsAt]; simp [hl, hr], hlast, hbl⟩

theorem closed_walk_exact {inputs : Bmc.CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) (env : Bmc.CoreDirectData.Taints) (hc : Bmc.CoreDirectData.Clean inputs env) :
    ∃ last, walkDirect env p e = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last := by
  obtain ⟨last, hw, hc, _⟩ := closed_walk_exact_at h env hc (by simp [BoolClean])
  exact ⟨last, hw, hc⟩

private theorem certify_closed_exact_at {inputs : Bmc.CoreDirectData.InputKeys} {bs : BoolKeys}
    {p : Path} {e : E M a} {ds : Edges} (h : ClosedAt inputs bs p e ds) :
    (certifyClosedAt inputs bs p e).map Subtype.val = some ds := by
  have complete : ∃ r, certifyClosedAt inputs bs p e = some r ∧ r.val = ds := by
    refine ClosedAt.rec
      (motive_1 := fun bs p e ds _ => ∃ r, certifyClosedAt inputs bs p e = some r ∧ r.val = ds)
      (motive_2 := fun bs p i xs ds _ => ∃ r, certifyClosedArmsAt inputs bs p i xs = some r ∧ r.val = ds)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intros; exact ⟨_, by rw [certifyClosedAt], rfl⟩
    · intros; exact ⟨_, by rw [certifyClosedAt], rfl⟩
    · intro bs p ann pann ty x y l r mode _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      refine ⟨⟨_, .discard mode left.property right.property⟩, ?_, rfl⟩
      cases mode <;> dsimp only [Bmc.CoreDirectData.seqNode] <;> rw [certifyClosedAt] <;> simp [hl, hr]
    · intro bs p ann pann s x y mode hl hs
      refine ⟨⟨_, .pair mode hl hs⟩, ?_, rfl⟩
      cases mode <;> dsimp only [Bmc.CoreDirectData.seqNode] <;> rw [certifyClosedAt] <;> simp [hl, hs]
    · intro bs p ann c x y l r ht _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      exact ⟨⟨_, .branch ht left.property right.property⟩, by rw [certifyClosedAt]; simp [ht, hl, hr], rfl⟩
    · intro bs p ann pann s rhs x ds hk ht _ ih
      obtain ⟨r, hr, rfl⟩ := ih
      exact ⟨⟨_, .let_ hk ht r.property⟩, by rw [certifyClosedAt]; simp [hk, ht, hr], rfl⟩
    · intro bs p ann x ds _ ih
      obtain ⟨r, hr, rfl⟩ := ih
      exact ⟨⟨_, .bound r.property⟩, by rw [certifyClosedAt]; simp [hr], rfl⟩
    · intro bs p ann xs ds ha _ ih
      obtain ⟨r, hr, rfl⟩ := ih
      exact ⟨⟨_, .par ha r.property⟩, by rw [certifyClosedAt]; simp [ha, hr], rfl⟩
    · intros; exact ⟨_, by rw [certifyClosedArmsAt], rfl⟩
    · intro bs p i x xs l r _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      exact ⟨⟨_, .cons left.property right.property⟩, by rw [certifyClosedArmsAt]; simp [hl, hr], rfl⟩
  exact Option.map_eq_some_iff.mpr complete

theorem certify_closed_exact {inputs : Bmc.CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) : (certifyClosed inputs p e).map Subtype.val = some ds :=
  certify_closed_exact_at h

theorem generate_direct_closed (inputs : Bmc.CoreDirectData.InputKeys) (e : E M a) (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) :
    Bmc.CoreVariadic.Lowers (fun _ => none) [] e g.val.body ∧ Closed inputs [] e g.val.data := by
  unfold generateDirect at h
  obtain ⟨ds, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    exact ⟨r.property, ds.property⟩
  · contradiction

theorem generate_direct_exact (inputs : Bmc.CoreDirectData.InputKeys) (e : E M a) (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) :
    Bmc.CoreVariadic.Lowers (fun _ => none) [] e g.val.body ∧ Exact [] e g.val.body ∧
    (∃ env, walkDirect (fun _ => []) [] e = some (env, g.val.data)) ∧
    g.val.preexec.addr = [] ∧ g.val.preexec.data = g.val.data.filter g.val.preexec.po.contains ∧
    g.val.preexec.ctrl = [] := by
  obtain ⟨hl, hd⟩ := generate_direct_closed inputs e g h
  obtain ⟨env, hw, _⟩ := closed_walk_exact hd (fun _ => []) (fun _ _ => rfl)
  exact ⟨hl, lowers_exact _ _ _ _ hl, ⟨env, hw⟩, rfl, rfl, rfl⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreVariadic
