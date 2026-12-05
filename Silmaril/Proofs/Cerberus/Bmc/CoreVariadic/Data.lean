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

theorem walk_direct_pair (inputs : Bmc.CoreDirectData.InputKeys) (env : Bmc.CoreDirectData.Taints)
    (s : Sym) (p : Path) (ann pann : List Annot) (x y : E M a) (mode : SeqMode)
    (hc : Bmc.CoreDirectData.Clean inputs env) (hl : Bmc.CoreDirectData.Link inputs s x y) :
    let src := pathId (child p 0)
    let dst := pathId (child p 1)
    let next := Bmc.CoreDirectData.bindLoad env s src
    walkDirect env p (.mk ann (Bmc.CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) =
      some (next, [(src, dst)]) ∧ Bmc.CoreDirectData.Clean inputs next := by
  obtain ⟨he, hn⟩ := Bmc.CoreDirectData.pair_taint inputs env s x y (pathId (child p 0)) (pathId (child p 1)) hc hl
  refine ⟨?_, hn⟩
  cases mode <;> rw [Bmc.CoreDirectData.seqNode, walkDirect] <;> simp [walkPair, he, Bmc.CoreDirectData.candidates]

theorem closed_walk_exact {inputs : Bmc.CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) (env : Bmc.CoreDirectData.Taints) (hc : Bmc.CoreDirectData.Clean inputs env) :
    ∃ last, walkDirect env p e = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last := by
  refine Closed.rec
    (motive_1 := fun p e ds _ => ∀ env, Bmc.CoreDirectData.Clean inputs env →
      ∃ last, walkDirect env p e = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last)
    (motive_2 := fun p i xs ds _ => ∀ env, Bmc.CoreDirectData.Clean inputs env →
      ∃ last, walkDirectArms env p i xs = some (last, ds) ∧ Bmc.CoreDirectData.Clean inputs last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h env hc
  · intros; exact ⟨_, by rw [walkDirect], ‹_›⟩
  · intros; exact ⟨_, by rw [walkDirect], ‹_›⟩
  · intro p ann pann ty x y l r mode _ _ ihl ihr env hc
    obtain ⟨next, hl, hn⟩ := ihl env hc
    obtain ⟨last, hr, hlast⟩ := ihr next hn
    refine ⟨last, ?_, hlast⟩
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, walkDirect] <;> simp [hl, hr]
  · intro p ann pann s x y mode hl env hc
    obtain ⟨hw, hn⟩ := walk_direct_pair inputs env s p ann pann x y mode hc hl
    exact ⟨_, hw, hn⟩
  · intro p ann c t x y l r ht _ _ ihl ihr env hc
    obtain ⟨next, hl, hn⟩ := ihl env hc
    obtain ⟨last, hr, hlast⟩ := ihr next hn
    exact ⟨last, by rw [walkDirect]; simp [ht, hl, hr], hlast⟩
  · intro p ann x ds _ ih env hc
    obtain ⟨last, hw, hlast⟩ := ih env hc
    exact ⟨last, by rw [walkDirect]; exact hw, hlast⟩
  · intro p ann xs ds _ _ ih env hc
    obtain ⟨last, hw, hlast⟩ := ih env hc
    exact ⟨last, by rw [walkDirect]; exact hw, hlast⟩
  · intros; exact ⟨_, by rw [walkDirectArms], ‹_›⟩
  · intro p i x xs l r _ _ ihl ihr env hc
    obtain ⟨next, hl, hn⟩ := ihl env hc
    obtain ⟨last, hr, hlast⟩ := ihr next hn
    exact ⟨last, by rw [walkDirectArms]; simp [hl, hr], hlast⟩

theorem certify_closed_exact {inputs : Bmc.CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) : (certifyClosed inputs p e).map Subtype.val = some ds := by
  have complete : ∃ r, certifyClosed inputs p e = some r ∧ r.val = ds := by
    refine Closed.rec
      (motive_1 := fun p e ds _ => ∃ r, certifyClosed inputs p e = some r ∧ r.val = ds)
      (motive_2 := fun p i xs ds _ => ∃ r, certifyClosedArms inputs p i xs = some r ∧ r.val = ds)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intros; exact ⟨_, by rw [certifyClosed], rfl⟩
    · intros; exact ⟨_, by rw [certifyClosed], rfl⟩
    · intro p ann pann ty x y l r mode _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      refine ⟨⟨_, .discard mode left.property right.property⟩, ?_, rfl⟩
      cases mode <;> dsimp only [Bmc.CoreDirectData.seqNode] <;> rw [certifyClosed] <;> simp [hl, hr]
    · intro p ann pann s x y mode hl
      refine ⟨⟨_, .pair mode hl⟩, ?_, rfl⟩
      cases mode <;> dsimp only [Bmc.CoreDirectData.seqNode] <;> rw [certifyClosed] <;> simp [hl]
    · intro p ann c t x y l r ht _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      refine ⟨⟨_, .branch ht left.property right.property⟩, ?_, rfl⟩
      rw [certifyClosed]
      split
      · simp_all
      · simp [hl, hr]
    · intro p ann x ds _ ih
      obtain ⟨r, hr, rfl⟩ := ih
      exact ⟨⟨_, .bound r.property⟩, by rw [certifyClosed]; simp [hr], rfl⟩
    · intro p ann xs ds ha _ ih
      obtain ⟨r, hr, rfl⟩ := ih
      exact ⟨⟨_, .par ha r.property⟩, by rw [certifyClosed]; simp [ha, hr], rfl⟩
    · intros; exact ⟨_, by rw [certifyClosedArms], rfl⟩
    · intro p i x xs l r _ _ ihl ihr
      obtain ⟨left, hl, rfl⟩ := ihl
      obtain ⟨right, hr, rfl⟩ := ihr
      exact ⟨⟨_, .cons left.property right.property⟩, by rw [certifyClosedArms]; simp [hl, hr], rfl⟩
  exact Option.map_eq_some_iff.mpr complete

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
