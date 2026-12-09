module

public import Silmaril.Cerberus.Bmc.CoreDirectData.Defs
public import Silmaril.Cerberus.Bmc.CoreAdapter.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreDirectData

open Silmaril.Cerberus
open Core Bmc.CoreDirectData Bmc.Preexec
open Bmc.CoreAdapter hiding certify
open Bmc.ScopedBody hiding certify

variable {M : MemoryModel} {a : Type}

theorem pair_taint (inputs : InputKeys) (env : Taints) (s : Sym) (x y : TypedExpr M a)
    (src dst : ActionId) (hc : Clean inputs env) (hl : Link inputs s x y) :
    sourcePair env s x y src dst = some (candidates [(src, dst)]) ∧ Clean inputs (bindLoad env s src) := by
  cases hx : loadShape x with
  | none => simp [Link, hx] at hl
  | some read =>
    cases hy : storeShape y with
    | none => simp [Link, hx, hy] at hl
    | some write =>
      obtain ⟨rank, rp⟩ := read
      obtain ⟨wrank, wp, value⟩ := write
      simp only [Link, hx, hy] at hl
      obtain ⟨_, he, hr, hw, hs⟩ := hl
      have hclean : Clean inputs (bindLoad env s src) := by
        intro k hk
        have hk' : k ≠ s.key := by intro heq; rw [heq, hs] at hk; contradiction
        simp [bindLoad, hk', hc k hk]
      have hv : bindLoad env s src value.key = [src] := by simp [bindLoad, he]
      exact ⟨by simp [sourcePair, hx, hy, hc rp.key hr, hclean wp.key hw, hv, candidates], hclean⟩

theorem sourceWalk_exact {inputs : InputKeys} {p : Path} {e : TypedExpr M a}
    {scope : Scope Unit} {data : Edges} (h : Derives inputs p e scope data) (env : Taints)
    (hc : Clean inputs env) : ∃ last, sourceWalk env p e = some (last, candidates data) ∧ Clean inputs last := by
  induction h generalizing env with
  | pure => exact ⟨env, by rw [sourceWalk], hc⟩
  | @seq p ann pann s x y src dst mode hl hs hd =>
    obtain ⟨he, hnext⟩ := pair_taint inputs env s x y src dst hc hl
    refine ⟨_, ?_, hnext⟩
    cases mode <;> simp only [seqNode] <;> rw [sourceWalk] <;> simp [hs, hd, he]
  | branch hb _ _ il ir =>
    obtain ⟨next, hn, hcn⟩ := il env hc
    obtain ⟨last, hl, hcl⟩ := ir next hcn
    exact ⟨last, by rw [sourceWalk]; simp [hb, hn, hl, appendDeps, candidates], hcl⟩
  | bound _ ih =>
    obtain ⟨last, hl, hcl⟩ := ih env hc
    exact ⟨last, by rw [sourceWalk]; exact hl, hcl⟩

theorem derive_sound (inputs : InputKeys) (p : Path) (e : TypedExpr M a) (scope : Scope Unit) (data : Edges)
    (h : derive inputs p e = some (scope, data)) : Derives inputs p e scope data := by
  obtain ⟨res, _, hr⟩ := Option.map_eq_some_iff.mp h
  have hv := res.property
  rw [hr] at hv
  exact hv

theorem generate_sound (inputs : InputKeys) (e : TypedExpr M a) (out : Preexecution Unit)
    (h : Bmc.CoreDirectData.generate inputs e = some out) :
    ∃ scope data rows, Derives inputs [] e scope data ∧
      Bmc.CoreActionMetadata.collect Bmc.CoreOccurrenceIds.idOf (Bmc.CoreActionMetadata.occurrences [] e) = some rows ∧
      Bmc.CoreAdapter.lowerPreexec (scope.facts (fun p _ => Bmc.CoreActionMetadata.Entries.leafAt rows p))
        e (candidates data) = .ok out ∧
      out.addr = [] ∧ out.data = data.filter out.po.contains ∧ out.ctrl = [] := by
  cases hd : derive inputs [] e with
  | none => simp [Bmc.CoreDirectData.generate, hd] at h
  | some pair =>
    obtain ⟨scope, data⟩ := pair
    cases hc : Bmc.CoreActionMetadata.collect Bmc.CoreOccurrenceIds.idOf (Bmc.CoreActionMetadata.occurrences [] e) with
    | none => simp [Bmc.CoreDirectData.generate, hd, hc] at h
    | some rows =>
      have hs : Bmc.CoreAdapter.lowerPreexec
          (scope.facts (fun p _ => Bmc.CoreActionMetadata.Entries.leafAt rows p)) e (candidates data) = .ok out := by
        cases hg : Bmc.CoreAdapter.lowerPreexec
            (scope.facts (fun p _ => Bmc.CoreActionMetadata.Entries.leafAt rows p)) e (candidates data) with
        | error err => simp [Bmc.CoreDirectData.generate, hd, hc, hg, Except.toOption] at h
        | ok ret =>
          have he : ret = out := by simpa [Bmc.CoreDirectData.generate, hd, hc, hg, Except.toOption] using h
          exact congrArg Except.ok he
      obtain ⟨_, _, hg⟩ := Bmc.CoreAdapter.lowerPreexec_sound _ _ _ _ hs
      have he := ((Bmc.CorePreexec.generate_eq_some _ _ _).mp hg).1
      exact ⟨scope, data, rows, derive_sound _ _ _ _ _ hd, rfl, hs, he ▸ ⟨rfl, rfl, rfl⟩⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreDirectData
