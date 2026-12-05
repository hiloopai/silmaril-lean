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

theorem generate_direct_exact (inputs : Bmc.CoreDirectData.InputKeys) (e : E M a) (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) :
    Bmc.CoreVariadic.Lowers (fun _ => none) [] e g.val.body ∧ Exact [] e g.val.body ∧
    (∃ env, walkDirect (fun _ => []) [] e = some (env, g.val.data)) ∧
    g.val.preexec.addr = [] ∧ g.val.preexec.data = g.val.data.filter g.val.preexec.po.contains ∧
    g.val.preexec.ctrl = [] := by
  unfold generateDirect at h
  obtain ⟨⟨env, data⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    exact ⟨r.property, lowers_exact _ _ _ _ r.property, ⟨env, hw⟩, rfl, rfl, rfl⟩
  · contradiction

end Silmaril.Proofs.Cerberus.Bmc.CoreVariadic
