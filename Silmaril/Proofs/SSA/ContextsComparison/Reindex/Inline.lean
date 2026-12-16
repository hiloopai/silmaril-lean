module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Thms

/-!
# Framing and inlining in Neel Krishnaswami's inductive program judgement

Adapts the frame argument of `Thread/SafeDLaws.lean` and
the induction of `Thread/PoolHoles.lean` in *ssa-v2*.
-/

public section

namespace SSA.ContextsComparison.Reindex.Proofs

open Nom SepAlg Pool Machine
open scoped ProdAlg

universe u

variable {A F W : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ j, Nominal A (H.Arg j)] [∀ j, Nominal A (H.Ret j)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {X : Type u} [Nominal A X] {Φ : Pool.Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {p f : Part A W F}

private theorem no_stop (E : Finset A) : frameStopD (fun _ => ∅) f E ⊆ ∅ :=
  fun _ ⟨_, _, h⟩ => h.elim

theorem frame (h : Holed M sem ty Φ Q Sp D p) :
    ∀ {pf}, Join p f pf → Holed M sem ty Φ (framePostD Q f) (frameStopD Sp f) D pf := by
  induction h <;> intro pf j
  case tree hc => exact .tree (hc.frame j)
  case hole hj hp hγ hp₁ hQ =>
    obtain ⟨ff, j₁, j₂⟩ := join_assoc hj j
    refine .hole j₂ hp hγ hp₁ ?_
    rintro E ⟨x, w⟩ ⟨w₁, hw, hm⟩
    obtain ⟨v, hv, hv'⟩ := join_assoc' hw j₁
    exact ⟨v, hv', hQ E ⟨w₁, hv, hm⟩⟩
  case bind hm hs hk hf _ _ ihc ihk =>
    refine .bind ?_ ?_ hk hf ((ihc j).conseq (fun _ => subset_rfl) no_stop) ?_
    · exact fun E G le _ ⟨z, hz, h⟩ => ⟨z, hz, hm E G le h⟩
    · exact fun E G le _ ⟨z, hz, h⟩ => ⟨z, hz, hs E G le h⟩
    · exact fun E z w he hz ⟨p, hj, hp⟩ => ihk E z p he hz hp hj
  case fork hP hp hj hk ha hs child _ _ ih =>
    obtain ⟨u, hu, hj'⟩ := join_assoc hj j
    refine .fork hP hp hj' hk ha hs ?_ ?_
    · intro a fresh pc pp hc split
      cases hP _ _ _ hc hp ⟨pp, join_comm split⟩ ⟨u, join_comm hj'⟩
      exact child a fresh _ _ hp hj
    · intro a fresh pc pp pp' hc split hdl
      cases hP _ _ _ hc hp ⟨pp, join_comm split⟩ ⟨u, join_comm hj'⟩
      cases join_cancel (join_comm split) (join_comm hj')
      obtain ⟨v, j₁, j₂⟩ := join_xchg hu hdl
      exact ih a fresh _ _ _ hp hj j₁ j₂
  case loop Y B _ _ Q D p C J s a hJ hs hC _ ha hm ih =>
    refine .conseq (.loop (J := framePostD J f) ?_ hs hC ?_ ha ⟨p, j, hm⟩)
      (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
    · exact fun E G le _ ⟨z, hz, h⟩ => ⟨z, hz, hJ E G le h⟩
    · rintro E b w he hb ⟨v, hv, hj⟩
      refine (ih E b v he hb hj hv).conseq ?_ no_stop
      rintro _ ⟨x, _⟩ ⟨z, hz, h⟩
      cases x <;> exact ⟨z, hz, h⟩
  case conseq _ hQ hS ih =>
    exact (ih j).conseq (fun E _ ⟨z, hz, h⟩ => ⟨z, hz, hQ E h⟩)
      (fun E _ ⟨z, hz, h⟩ => ⟨z, hz, hS E h⟩)

variable {H' : ActSig.{u}} [∀ j, Nominal A (H'.Arg j)] [∀ j, Nominal A (H'.Ret j)]
  {ty' : HoleTy A W F H'} {ρ : Pool.Fill A S F H' → Pool.Fill A S F H}

theorem inline (hs : ∀ s r, Pool.Fill.Supports s r → Pool.Fill.Supports s (ρ r))
    (hc : ∀ k z E v, supp z ⊆ E → supp v ⊆ E → v ∈ ty.pre k z →
      Holed M sem ty' (fun r => ρ r k z) (ty.post k z) (fun _ => ∅) E v)
    (h : Holed M sem ty Φ Q Sp D p) :
    Holed M sem ty' (fun r => Φ (ρ r)) Q Sp D p := by
  induction h with
  | tree ht => exact .tree ht
  | hole hj hm hz hp hQ =>
    exact (frame (hc _ _ _ _ hz hp hm) hj).conseq hQ (fun E => (no_stop E).trans (Set.empty_subset _))
  | bind hQ hS hd hk _ _ ihc ihk =>
    exact .bind hQ hS hd (fun s r hr => hk s _ (hs s r hr)) ihc ihk
  | loop hJ hd hC _ ha hm ih =>
    exact .loop hJ hd (fun s r hr => hC s _ (hs s r hr)) ih ha hm
  | fork hP hp hj hd ha hk _ _ ihc ihp =>
    exact .fork hP hp hj hd ha (fun s r hr => hk s _ (hs s r hr)) ihc ihp
  | conseq _ hQ hS ih => exact ih.conseq hQ hS

end SSA.ContextsComparison.Reindex.Proofs
