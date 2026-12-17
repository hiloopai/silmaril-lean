module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms

/-! # A refill peak beside moving frames
New proofs for Neel Krishnaswami's SSA. See
[the notice](../../../../NOTICES/KrishnaswamiSSA).
-/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "M" => Model.Mt (model 𝔸)

variable {Q J : Fam 𝔸 Unit (Heap 𝔸)} {h : Heap 𝔸} {n : Finset 𝔸}

theorem seq_support {c d : (I).T PUnit}
    (hc : Supports (↑n : Set 𝔸) c) (hd : Supports (↑n : Set 𝔸) d) :
    Supports (↑n : Set 𝔸) (c.bind fun _ => d) := by
  have hk : FunSupports (↑n : Set 𝔸) (fun _ : PUnit => d) := fun π hp _ => hd π hp
  simpa only [Set.union_self] using Tree.supports_bind hc hk

private theorem seq_refines {c d z : (I).T PUnit} (hc : Supports (↑n : Set 𝔸) c)
    (hd : Supports (↑n : Set 𝔸) d) (hz : Supports (↑n : Set 𝔸) z)
    (hh : supp h ⊆ n) (e : (M).RefNom n c d h) :
    (M).RefNom n (c.bind fun _ => z) (d.bind fun _ => z) h := by
  have hk : FunSupports (↑n : Set 𝔸) (fun _ : PUnit => z) := fun π hp _ => hz π hp
  refine RelHalf.refNom mt_noInvent Heap.w1 (seq_support hc hz) (seq_support hd hz) hh ?_
  apply RelHalf.bind mt_equivariant mt_noInvent Heap.w1 hc hd hh hk hk
    (e.relHalf mt_equivariant hd hh)
  intros
  exact RelHalf.id (by intros; rfl)

theorem unit_bind_ret (c : (I).T PUnit) :
    (c.bind fun _ => Tree.ret PUnit.unit) = c := Tree.bind_ret c

theorem inhale_sandwich (sub : J.sat () ⊆ Q.sat ()) (hd : Q.Determinate)
    (hn : ∀ p ∈ J.sat (), supp (𝔸 := 𝔸) p ⊆ supp J)
    (sj : supp (𝔸 := 𝔸) J ⊆ n) (sq : supp Q ⊆ n) (sh : supp h ⊆ n) :
    (M).AgreeNom n (((I).inhale .unit J).bind fun _ =>
      ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J) ((I).inhale .unit J) h := by
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ n := supp_subset fun _ _ => rfl
  have si : Supports (↑n : Set 𝔸) ((I).inhale .unit J) := supports_inhaleT sj
  have se : Supports (↑n : Set 𝔸) ((I).exhale .unit Q) := supports_exhaleT sq
  refine agreeNom_iff.mpr ⟨?_, ?_⟩
  · have t : (M).Returns h PUnit.unit 2
        (((I).inhale .unit J).bind fun _ =>
          ((I).exhale .unit Q).bind fun _ => Tree.ret PUnit.unit) h :=
      returns_inhale_exhale Heap.w1 (fun _ _ hp => ⟨.unit, sub hp⟩) (fun _ => hd) h _
    rw [unit_bind_ret] at t
    have r := seq_refines (seq_support si se) (supports_ret_of_supp hu) si sh (t.refNom sh hu)
    simpa only [Tree.bind_assoc, Tree.ret_bind] using r
  · have hk : FunSupports (↑n : Set 𝔸)
        (fun _ : PUnit => ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J) :=
      fun π hp _ => seq_support se si π hp
    conv => enter [3]; rw [← unit_bind_ret ((I).inhale .unit J)]
    refine refNom_op_frameRun mt_noInvent Heap.w1 (by rw [ActSig.supp_act]; exact sj) sh hu hk ?_
    intro g w B x w' h' hj step hj'
    obtain ⟨p, hp, jp, hb⟩ := inhale_step_part Heap.w1 (join_emp w) step (join_emp w')
    have hx : supp (𝔸 := 𝔸) (x, p) ⊆ supp (𝔸 := 𝔸) J := by
      rw [supp_prod]
      exact Finset.union_subset (supp_subset fun _ _ => rfl) (hn p hp)
    have he : B = ∅ := hb.trans (Finset.sdiff_eq_empty_iff_subset.mpr hx)
    clear hb
    subst B
    refine ⟨x, step, fun F => ?_⟩
    have rem : (M).Step ((I).exhale .unit Q) w' ∅ (Tree.ret PUnit.unit) w :=
      step_exhale_of Heap.w1 hd jp (sub hp)
    have back : (M).FrameRun g (F ∪ ∅) ((I).inhale .unit J) h (∅ ∪ ∅) .unit h' :=
      .step hj step hj' (Finset.disjoint_empty_left _) (.ret _ _ _)
    exact ⟨_, FrameRun.op_bind (fun π hπ _ => si π hπ) hj' rem hj
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) back⟩

private theorem append_agrees {c d z : (I).T PUnit} (hc : Supports (↑n : Set 𝔸) c)
    (hd : Supports (↑n : Set 𝔸) d) (hz : Supports (↑n : Set 𝔸) z)
    (hh : supp h ⊆ n) (e : (M).AgreeNom n c d h) :
    (M).AgreeNom n (c.bind fun _ => z) (d.bind fun _ => z) h :=
  AgreeNom.bind mt_equivariant mt_noInvent Heap.w1 hc hd hh
    (fun π hp _ => hz π hp) (fun π hp _ => hz π hp) e (fun _ _ _ => .refl _ _ _)

theorem reset_absorb {P K : Fam 𝔸 Unit (Heap 𝔸)}
    (sub : P.sat () ⊆ Q.sat ()) (fj : J.sat () ⊆ Q.sat ())
    (hd : Q.Determinate) (dp : P.Determinate) (hp : h ∈ star (P.sat ()) Set.univ)
    (alt : K = P ∨ (K = J ∧ ∀ p ∈ J.sat (), supp (𝔸 := 𝔸) p ⊆ supp J))
    (sj : supp J ⊆ n) (sq : supp Q ⊆ n) (sp : supp P ⊆ n) (sh : supp h ⊆ n) :
    (M).AgreeNom n (((I).exhale .unit P).bind fun _ => ((I).inhale .unit K).bind fun _ =>
      ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J)
      (((I).exhale .unit Q).bind fun _ => (I).inhale .unit J) h := by
  have si : Supports (↑n : Set 𝔸) ((I).inhale .unit J) := supports_inhaleT sj
  have se : Supports (↑n : Set 𝔸) ((I).exhale .unit Q) := supports_exhaleT sq
  have sx : Supports (↑n : Set 𝔸) ((I).exhale .unit P) := supports_exhaleT sp
  rcases alt with eq | ⟨eq, fresh⟩
  · subst K
    have sP : Supports (↑n : Set 𝔸) ((I).inhale .unit P) := supports_inhaleT sp
    have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ n := supp_subset fun _ _ => rfl
    have z : (M).AgreeNom n (((I).exhale .unit P).bind fun _ =>
        ((I).inhale .unit P).bind fun _ => ((I).exhale .unit Q).bind fun _ => Tree.ret ())
        (((I).exhale .unit Q).bind fun _ => Tree.ret ()) h :=
      agreeNom_havoc_exhale noInvent Heap.w1 w2 (fun _ _ t => ⟨(), sub t⟩) dp hd sp sq sh hu hp
    rw [unit_bind_ret] at z
    have r := append_agrees (seq_support sx (seq_support sP se)) se si sh z
    simpa only [Tree.bind_assoc] using r
  · subst K
    have z : (M).AgreeNom n ((I).exhale .unit Q) ((I).exhale .unit P) h :=
      agreeNom_exhale_weaken Heap.w1 (fun _ => sub) hd hp sp sq
    apply AgreeNom.bind mt_equivariant mt_noInvent Heap.w1 sx se sh
      (fun π hπ _ => seq_support si (seq_support se si) π hπ) (fun π hπ _ => si π hπ) z.symm
    intro x h' _
    have big : n ⊆ n ∪ supp x ∪ supp h' := Finset.subset_union_left.trans Finset.subset_union_left
    exact inhale_sandwich fj hd fresh (sj.trans big) (sq.trans big) Finset.subset_union_right

end SSA.HavocResponse.Proofs
