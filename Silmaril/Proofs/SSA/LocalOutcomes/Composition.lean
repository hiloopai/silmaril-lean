module

public import Silmaril.SSA.LocalOutcomes.Framing.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Returning a value is local at any resource. -/
theorem Proofs.local_ret (x : X) (h : W) : LocalAt M (Tree.ret x) h := by
  refine ⟨fun _ => M.not_faults_ret, ?_, fun _ _ d => (M.not_diverges_ret d).elim⟩
  rintro g w k v o j l ⟨B, y, u, he, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp he
  exact ⟨∅, _, h, _, v, rfl, by simp, j, l, ∅, _, v, .ret _ _, rfl⟩

/-- Pure divergence is local. -/
theorem Proofs.local_bot (h : W) : LocalAt M (⊥ : Tree S.R X) h := by
  refine ⟨fun _ => M.not_faults_bot, ?_, fun _ _ _ => M.diverges_bot⟩
  rintro _ _ _ _ _ _ _ ⟨_, _, _, he, _⟩
  exact (M.not_exits_bot he).elim

/-- The port's step-level locality suffices wherever the action does not fault. -/
theorem Proofs.of_localAct (hE : M.Equivariant) {a : S.Act} {h : W}
    (ha : M.LocalAct a) (hf : M.step a h ≠ none) : LocalAt M (Tree.op a) h := by
  refine ⟨fun j e => ha.safe hf j (faults_op_iff.mp e), ?_, fun _ _ d => (not_diverges_op d).elim⟩
  rintro g w k v o j l ⟨_, _, _, he, rfl⟩
  obtain ⟨B, x, u, he', eq, hd⟩ := he.exists_rep_disjoint hE (supp g ∪ supp k)
  obtain ⟨O, st, hm, hb, da, dw⟩ := exits_op_iff.mp he'
  obtain ⟨p, jp⟩ := ha.frame hf j st hm hb da dw
  obtain ⟨t, O', jt, st', hm'⟩ := ha.move hf j st hm hb da dw jp l
    (hd.mono_right Finset.subset_union_right)
  exact ⟨B, x, p, u, t, eq, hd, jp, jt, exitsTo_op_iff.mpr ⟨O', st', hm'⟩⟩

/-- A diverging continuation after a nominal exit. The exit need only
be represented by the specified binders, value and state. -/
theorem Proofs.div_after (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {sd B : Finset 𝔸} {w u : W} {x : X} (hd : FunSupports (↑sd : Set 𝔸) d)
    (he : M.ExitsTo c w (Res.mk B (x, u))) (hb : Disjoint B sd) (hv : M.Diverges (d x) u) :
    M.Diverges (c.bind d) w := by
  obtain ⟨_, _, _, hx, eq⟩ := he
  obtain ⟨C, y, v, hy, eq', hc⟩ := hx.exists_rep_disjoint hE sd
  exact Diverges.bind_right hd hy hc (hv.transport hE hd (eq.trans eq') hb hc)

/-- Sequencing preserves locality. The postcondition connects the owned parts
even when a run has fresh names and there are several possible successors. -/
theorem Proofs.local_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)}
    {s sd sQ : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (ht : M.Triple c P Q) (hc : Local M c P)
    (hk : ∀ x, Local M (d x) {p | (x, p) ∈ Q}) : Local M (c.bind d) P := by
  intro h hh
  have L := hc h hh
  have next : ∀ {g k w v B x u}, Join h g w → Join h k v → M.Exits c w B x u →
      Disjoint B (supp g ∪ supp k ∪ sQ) →
      ∃ p t, Join p g u ∧ Join p k t ∧ M.ExitsTo c v (Res.mk B (x, t)) ∧ LocalAt M (d x) p := by
    intro g k w v B x u j l hx hb
    obtain ⟨p, t, ju, jt, he⟩ := move hW L j l ⟨_, _, _, hx, rfl⟩
      (hb.mono_right Finset.subset_union_left)
    obtain ⟨p', ju', hp⟩ := ht.exits hQ hh j hx (hb.mono_right
      (Finset.union_subset_union Finset.subset_union_left (by rfl)))
    rw [join_cancel ju' ju] at hp
    exact ⟨p, t, ju, jt, he, hk x p hp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g w j hf
    rcases Halts.of_bind hE hE.fault hs hf (supp g ∪ sQ) with hf | ⟨_, x, _, he, hb, hf⟩
    · exact L.safe j hf
    · obtain ⟨p, ju, hp⟩ := ht.exits hQ hh j he hb
      exact (hk x p hp).safe ju hf
  · rintro g w k v o j l ⟨_, _, _, he, rfl⟩
    obtain ⟨B, x, u, C, y, z, hx, hy, hf, eq⟩ := he.of_bind hE hs (supp g ∪ supp k ∪ sQ ∪ sd)
    have hb := hf.mono_left Finset.subset_union_left
    obtain ⟨p, t, ju, jt, he', L'⟩ := next j l hx (hb.mono_right Finset.subset_union_left)
    have hbc := hf.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    obtain ⟨q, z', jz, jz', hy'⟩ := move hW L' ju jt ⟨_, _, _, hy, rfl⟩
      (hbc.mono_left Finset.subset_union_right)
    exact ⟨B ∪ C, y, q, z, z', eq, hbc, jz, jz',
      he'.bind hE hI hd (hb.mono_right Finset.subset_union_right) hy'⟩
  · intro g w k v j l hv
    rcases hv.of_bind hE hs (supp g ∪ supp k ∪ sQ ∪ sd) with hv | ⟨B, x, u, hx, hb, hv⟩
    · exact (L.div j l hv).bind_left hE hd
    · obtain ⟨p, t, ju, jt, he', L'⟩ := next j l hx (hb.mono_right Finset.subset_union_left)
      exact Proofs.div_after hE hd he' (hb.mono_right Finset.subset_union_right) (L'.div ju jt hv)

end SSA.LocalOutcomes
