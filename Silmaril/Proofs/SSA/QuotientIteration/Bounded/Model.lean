module

public import Silmaril.SSA.QuotientIteration.Bounded.Operations.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Bounded.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s d : Finset 𝔸} {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {a : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {b : Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}

variable (H : Hypotheses M sem) {f : X → Comp M sem Y} {g : Y → Comp M sem Z}

private theorem repRet : Represents (M := M) (sem := sem) (X := X) ret FsTree.ret :=
  ⟨⟨∅, Bound.ret ∅⟩, fun _ => rfl⟩

private theorem repComp (hf : Represents f a) {t : Z → X} (ht : FsFun 𝔸 t) :
    Represents (fun z => f (t z)) (fun z => a (t z)) := by
  obtain ⟨s, hs⟩ := hf.1
  obtain ⟨d, hd⟩ := ht
  change FunSupports (↑d : Set 𝔸) t at hd
  exact ⟨⟨s ∪ d, (hs.mono Finset.subset_union_left).comp (hd.mono (by simp))⟩, fun z => hf.2 (t z)⟩

private theorem repElim {k : Z → Comp M sem Y} {c}
    (hf : Represents f a) (hk : Represents k c) :
    Represents (Sum.elim f k) (Sum.elim a c) := by
  obtain ⟨s, hs⟩ := hf.1
  obtain ⟨d, hd⟩ := hk.1
  refine ⟨⟨s ∪ d, (hs.mono Finset.subset_union_left).elim (hd.mono Finset.subset_union_right)⟩, ?_⟩
  rintro (x | z)
  · exact hf.2 x
  · exact hk.2 z

-- A common supported continuation on pairs can be specialized at any
-- input. Its new parameters include the names of that input.
private theorem repBind (hf : Represents f a) {k : X → Y → Comp M sem Z}
    {c : X → Y → FsTree 𝔸 (thrSigF 𝔸 F S) Z}
    (hk : Represents (fun p : X × Y => k p.1 p.2) (fun p : X × Y => c p.1 p.2)) :
    Represents (fun x => bind H (f x) (k x)) (fun x => FsTree.bind (a x) (c x)) := by
  obtain ⟨s, hs⟩ := hf.1
  obtain ⟨d, hd⟩ := hk.1
  refine ⟨(hs.mono (d := s ∪ d) Finset.subset_union_left).bind (hd.mono Finset.subset_union_right), fun x => ?_⟩
  have hcx : Represents (k x) (c x) :=
    ⟨⟨d ∪ supp x, hd.param Finset.subset_union_left ((supp_supports x).mono (by simp))⟩,
       fun y => hk.2 (x, y)⟩
  exact (bind_eq H (hs.returns x).safe (hf.2 x) hcx).symm

private theorem repSeq (hf : Represents f a) (hg : Represents g b) :
    Represents (fun x => bind H (f x) g) (fun x => FsTree.bind (a x) b) :=
  repBind H (c := fun _ => b) hf (repComp hg FsFun.snd)

theorem adm_ret : Adm (ret : X → Comp M sem X) := ⟨_, repRet⟩

theorem adm_const (v : Comp M sem Y) : Adm (fun _ : X => v) := by
  obtain ⟨s, n, h, eq⟩ := v.property
  exact ⟨fun _ => n, ⟨s, Bound.const h⟩, fun _ => eq⟩

theorem adm_comp {t : Z → X} (hf : Adm f) (ht : FsFun 𝔸 t) : Adm (fun z => f (t z)) :=
  ⟨_, repComp hf.choose_spec ht⟩

theorem adm_elim {k : Z → Comp M sem Y} (hf : Adm f) (hk : Adm k) : Adm (Sum.elim f k) :=
  ⟨_, repElim hf.choose_spec hk.choose_spec⟩

theorem adm_bind {k : X → Y → Comp M sem Z} (hf : Adm f)
    (hk : Adm (fun p : X × Y => k p.1 p.2)) : Adm (fun x => bind H (f x) (k x)) :=
  ⟨_, repBind H (c := fun x y => hk.choose (x, y)) hf.choose_spec hk.choose_spec⟩

theorem adm_dagger {k : X → Comp M sem (Y ⊕ X)} (hk : Adm k) : Adm (dagger H k) :=
  ⟨_, Represents.dagger H hk.choose_spec⟩

theorem ret_bind (x : X) (hf : Adm f) : bind H (ret x) f = f x := by
  obtain ⟨a, ha⟩ := hf
  apply Subtype.ext
  rw [bind_eq H (safe_ret x) (repRet.2 x) ha, FsTree.ret_bind _ ha.lift.1, ha.2]

theorem bind_ret (v : Comp M sem X) : bind H v ret = v := by
  obtain ⟨_, _, h, e⟩ := v.property
  apply Subtype.ext
  rw [bind_eq H h.safe e repRet, FsTree.bind_ret, e]

theorem bind_assoc (v : Comp M sem X) (hf : Adm f) (hg : Adm g) :
    bind H (bind H v f) g = bind H v (fun x => bind H (f x) g) := by
  obtain ⟨_, m, h, e⟩ := v.property
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hs := safe_bind H h.safe ha.lift.1 (fun i => (ha.lift.2 i).1)
  apply Subtype.ext
  rw [bind_eq H hs (bind_eq H h.safe e ha).symm hb, bind_eq H h.safe e (repSeq H ha hb),
    FsTree.bind_assoc _ ha.lift.1 hb.lift.1]

private theorem agree {k : X → Comp M sem Y} {c} (ha : Represents f a) (hc : Represents k c)
    {x : X} (e : a x = c x) : f x = k x :=
  Subtype.ext ((ha.2 x).symm.trans ((congrArg (toPool M sem) e).trans (hc.2 x)))

theorem dagger_fix {k : X → Comp M sem (Y ⊕ X)} (x : X) (hk : Adm k) :
    dagger H k x = bind H (k x) (Sum.elim ret (dagger H k)) := by
  obtain ⟨_, hc⟩ := hk
  have loop := Represents.dagger H hc
  exact agree loop (repSeq H hc (repElim repRet loop)) (FsTree.dagger_fix x hc.lift.1)

theorem dagger_nat {k : X → Comp M sem (Y ⊕ X)} (x : X) (hk : Adm k) (hg : Adm g) :
    bind H (dagger H k x) g =
      dagger H (fun x => bind H (k x) (Sum.elim (fun y => bind H (g y) (fun z => ret (.inl z)))
        (fun x' => ret (.inr x')))) x := by
  obtain ⟨_, hc⟩ := hk
  obtain ⟨_, hb⟩ := hg
  exact agree (repSeq H (Represents.dagger H hc) hb)
    (Represents.dagger H (repSeq H hc
      (repElim (repSeq H hb (repComp repRet FsFun.inl)) (repComp repRet FsFun.inr))))
    (FsTree.dagger_nat x hc.lift.1 hb.lift.1)

theorem dagger_codiag {k : X → Comp M sem ((Y ⊕ X) ⊕ X)} (x : X) (hk : Adm k) :
    dagger H (dagger H k) x =
      dagger H (fun i => bind H (k i) (Sum.elim ret (fun x' => ret (.inr x')))) x := by
  obtain ⟨_, hc⟩ := hk
  exact agree (Represents.dagger H (Represents.dagger H hc))
    (Represents.dagger H (repSeq H hc (repElim repRet (repComp repRet FsFun.inr))))
    (FsTree.dagger_codiag x hc.lift.1)

theorem dagger_unif {k : X → Comp M sem (Y ⊕ X)} {l : Z → Comp M sem (Y ⊕ Z)}
    {t : Z → X} (hk : Adm k) (hl : Adm l) (ht : FsFun 𝔸 t)
    (sq : ∀ z, k (t z) = bind H (l z)
      (Sum.elim (fun y => ret (.inl y)) (fun z' => ret (.inr (t z')))))
    (z : Z) : dagger H k (t z) = dagger H l z := by
  have h := hl.choose_spec
  obtain ⟨s, hs⟩ := h.1
  apply Subtype.ext
  rw [dagger_val H hk, dagger_val H hl]
  refine dagger_of_bound H h.lift hs ht ?_ z
  intro i
  rw [Arrow.seq_run]
  let ren : Y ⊕ Z → Comp M sem (Y ⊕ X) :=
    Sum.elim (fun y => ret (.inl y)) (fun z' => ret (.inr (t z')))
  have hr : Adm ren := adm_elim (adm_comp adm_ret FsFun.inl) (adm_comp adm_ret (FsFun.inr.comp ht))
  have he : arrow ren hr = Arrow.rename t ht :=
    Lift.eq (repElim (repComp repRet FsFun.inl) (repComp repRet (FsFun.inr.comp ht))).lift
      (Lift.elim (Lift.pure ..) (Lift.pure ..)) (fun _ => rfl)
  change (k (t i)).val = QuotientIteration.bind (l i).val _ _
  rw [sq i, bind_val H (l i) hr, he]

end Silmaril.SSA.QuotientIteration.Bounded.Proofs
