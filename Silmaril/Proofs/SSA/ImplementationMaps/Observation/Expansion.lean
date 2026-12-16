module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Strict

/-! Test for blocking at individual nodes, then use least expansion on the strict machines. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]

private theorem strict_of {M N : Machine 𝔸 S W} (ne : N.Equivariant) (ni : N.NoInvent)
    (me : M.Equivariant) (mi : M.NoInvent) {c d : Tree S.R X} {s t : Finset 𝔸}
    (hc : Supports (↑s : Set 𝔸) c) (hd : Supports (↑t : Set 𝔸) d)
    (k : Preserves M N c d) (b : ∀ w, ¬ N.Faults c w → ¬ N.Blocked c w → ¬ M.Blocked d w) :
    Preserves (strict M) (strict N) c d := by
  intro w hf
  obtain ⟨nf, nb⟩ := not_or.mp (mt strict_faults.mpr hf)
  have e := k w nf
  have mf := ((out_iff nf).mp e).1
  have ok : ¬ (strict M).Faults d w := mt strict_faults.mp (not_or.mpr ⟨mf, b w nf nb⟩)
  exact (strict_out ne ni hc hf).trans (e.trans (strict_out me mi hd ok).symm)

variable {Sg : Sig} {I : Model 𝔸 Sg W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  {e : I.T X} {s : Finset 𝔸}

private theorem ghost_block (a : I.sig.Act) (hg : a.kind.isRight) (w : W) :
    (reduct F keep).M.Blocked (Tree.op a) w ↔ I.M.Blocked (F.fullCode a) w := by
  rcases a with ⟨f | k, x⟩
  · cases hg
  · change _ ↔ I.M.Blocked (Tree.op _) w
    rw [blocked_op_iff, blocked_op_iff]
    cases k <;> rfl

include he hi hw in
theorem strict_forward (hu : Unblocked F) (hs : Supports (↑s : Set 𝔸) e) :
    Preserves (strict I.M) (strict (reduct F keep).M) e (expand F.fullCode e) := by
  have ne : (reduct F keep).M.Equivariant := withGhost_equivariant (reduct_equivariant keep he)
  have ni : (reduct F keep).M.NoInvent := withGhost_noInvent (reduct_noInvent keep hi hw) hw
  have me : I.M.Equivariant := withGhost_equivariant he
  have mi : I.M.NoInvent := withGhost_noInvent hi hw
  refine expansion (pull_equivariant natural_op ne) (pull_equivariant natural_op me)
    (pull_noInvent natural_op ni) (pull_noInvent natural_op mi) (fullCode_natural F) ?_ hs
  intro a
  refine strict_of ne ni me mi (natural_support natural_op a)
    (natural_support (fullCode_natural F) a) (reduct_op keep a) ?_
  intro w nf nb
  rcases a with ⟨f | k, x⟩
  · obtain ⟨O, st⟩ := Option.ne_none_iff_exists'.mp (mt faults_op_iff.mpr nf)
    exact hu ⟨f, x⟩ w (collapse_some.mp st).1
  · exact mt (ghost_block keep ⟨.inr k, x⟩ rfl w).mpr nb

include he hi hw in
theorem strict_reverse (hp : Progress F) (hs : Supports (↑s : Set 𝔸) e) :
    Preserves (strict (reduct F keep).M) (strict I.M) (expand F.fullCode e) e := by
  have ne : (reduct F keep).M.Equivariant := withGhost_equivariant (reduct_equivariant keep he)
  have ni : (reduct F keep).M.NoInvent := withGhost_noInvent (reduct_noInvent keep hi hw) hw
  have me : I.M.Equivariant := withGhost_equivariant he
  have mi : I.M.NoInvent := withGhost_noInvent hi hw
  have k : ∀ a, Preserves (strict (reduct F keep).M) (strict I.M) (F.fullCode a) (Tree.op a) := by
    intro a
    have back := reverse_out keep he hi hw hp (natural_support natural_op a)
    rw [expand_op] at back
    refine strict_of me mi ne ni (natural_support (fullCode_natural F) a)
      (natural_support natural_op a) back ?_
    intro w _ nb
    rcases a with ⟨f | k, x⟩
    · intro h
      have st := blocked_op_iff.mp h
      change (pull I.M F.code).step ⟨f, x⟩ w = some ∅ at st
      exact (pull_nonempty st).ne_empty rfl
    · exact mt (ghost_block keep ⟨.inr k, x⟩ rfl w).mp nb
  have ret := compare_expansions (pull_equivariant natural_op me) (pull_equivariant natural_op ne)
    (pull_noInvent natural_op mi) (pull_noInvent natural_op ni) (fullCode_natural F) natural_op k hs
  rwa [expand_id] at ret

theorem unblocked_of_noInhale (h0 : Silmaril.SSA.SpawnLaws.Progress I)
    (bodies : ∀ f t, F.body f = some t → Silmaril.SSA.SpawnLaws.NoInhale t) : Unblocked F := by
  rintro ⟨f, a⟩ w _
  cases hb : F.body f with
  | none =>
    have ec : F.code ⟨f, a⟩ = I.act f a := by simp only [Syntax.code, hb]; rfl
    rw [ec]
    intro h
    have eq := blocked_op_iff.mp h
    exact Set.not_nonempty_empty (h0 ⟨f, a⟩ w ∅ eq)
  | some t =>
    simp only [Syntax.code, hb]
    exact Silmaril.SSA.SpawnLaws.unblocked_reg h0 (bodies f t hb) ((), a) w

theorem unblocked_of_specs {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
    (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : ∀ f, (F.body f).isSome → Covers F keep U f) : Unblocked F := by
  rintro ⟨f, a⟩ w accept
  cases hb : F.body f with
  | none =>
    have ec : F.code ⟨f, a⟩ = I.act f a := by simp only [Syntax.code, hb]; rfl
    rw [ec] at accept ⊢
    obtain ⟨o, e⟩ := accept.2.2
    obtain ⟨O, st, ho⟩ := exitsTo_op_iff.mp e
    exact fun h => (Set.nonempty_iff_ne_empty.mp ⟨o, ho⟩) (Option.some.inj (st.symm.trans (blocked_op_iff.mp h)))
  | some t =>
    obtain ⟨b, h, g, hh, hj⟩ := cover f (by simp [hb]) a w accept
    have hd := H.typed hb (input U f) (.var .z)
    have ht := Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms hd (((), a), b)
    rw [← instance_den K U hb a b]
    exact (ht.1.2 h hh g w hj).2

end SSA.Ref.ImplementationMaps.Proofs
