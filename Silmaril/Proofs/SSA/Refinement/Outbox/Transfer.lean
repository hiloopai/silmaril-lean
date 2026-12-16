module

public import Silmaril.SSA.Refinement.Outbox.Defs
import Silmaril.Proofs.SSA.Refinement.Outbox.Recorder
import Silmaril.Proofs.SSA.Refinement.Outbox.Reach

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
namespace Proofs

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem along {u v : Finset A × Pool.Cfg A S W F X × E.Q} (hr : (sys M sem E).Reach u v)
    (hf : Fits sem u.2.1 (E.part u.2.2)) : u.1 ⊆ v.1 ∧ Fits sem v.2.1 (E.part v.2.2) := by
  induction hr with
  | refl => exact ⟨Finset.Subset.refl _, hf⟩
  | tail _ h ih =>
    rcases h with hs | ⟨b, hm⟩
    · cases hs with
      | mk _ hs _ =>
        exact ⟨(ih.1.trans Finset.subset_union_left).trans Finset.subset_union_left, hs.fits ih.2⟩
    · cases hm with
      | mk _ _ _ hf' _ =>
        exact ⟨(ih.1.trans Finset.subset_union_left).trans Finset.subset_union_left, hf'⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem seen_iff {σ : Pool.Cfg A S W F X} (hf : Fits sem σ (E.part q)) :
    Seen M sem E (D, σ, q) q' i x r a ↔
      ∃ g, Covers M sem (recorder E) D σ (.inl q) (.inr (q', .cont i x r a, g)) := by
  constructor
  · rintro ⟨_, _, hr, ho, rfl⟩
    exact collect hr (along hr hf).2 ho
  · rintro ⟨_, hc⟩
    exact recover hc

omit [∀ k, Nominal A (S.Arg k)] in
theorem transfer [MulAction (FinPerm A) E.Q] (hle : ShowsFinS M sem Sp s c c' p)
    (hs : s ⊆ D) (he : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hx : Seen M sem E (D, Cfg.one T t c p o, q) q' i x r a) :
    Seen M sem E (D, Cfg.one T t c' p o, q) q' i x r a := by
  obtain ⟨g, hc⟩ := (seen_iff hf).mp hx
  have hs' : Start (recorder E) D T t p o (.inl q) :=
    ⟨named he.env, he.id, he.tbl, he.part, he.tok, fun π hπ => congrArg Sum.inl (he.state π hπ)⟩
  exact recover (hle.covers (recorder E) D (.inl q) t T o hs hs' ho hf _ hc)

omit [∀ k, Nominal A (S.Arg k)] in
theorem constant (hle : ShowsFinS M sem Sp s c c' p) {P : Set (X × Part A W F)}
    (hv : Returns M sem (fun _ => P) Sp s c' p) : Returns M sem (fun _ => P) Sp s c p := by
  intro E inst D q t T o hs he ho hf K σ q' hr i x r hy
  obtain ⟨K', τ, hr', hy', _⟩ := transfer hle hs he ho hf ⟨K, σ, hr, hy, rfl⟩
  exact hv E D q t T o hs he ho (fits_one_iff.mp hf) K' τ q' hr' i x r hy'

private theorem known_result [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W)
    (hs : s ⊆ D) (he : Start E D T t p o q) (hc : Supports (↑s : Set A) c)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q)) {K σ}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q'))
    (hy : σ.out.val i = some (x, r)) : s ∪ supp (x, r) ⊆ K := by
  have hk := Known.reach hw hr (he.known (hc.mono hs))
  obtain ⟨_, hx, hp⟩ := Cfg.supports_out hk.pool hy
  rw [supp_prod]
  exact Finset.union_subset (hs.trans (along hr hf).1) (Finset.union_subset hx hp)

theorem down (hw : NomSepAlg.W1 A W) (hle : LeSRev M sem Sp s c c' p)
    (hi : Independent s Post) (hv : Returns M sem Post Sp s c' p) : Returns M sem Post Sp s c p := by
  intro E inst D q t T o hs he ho hf K σ q' hr i x r hy
  obtain ⟨K', τ, hr', hy', _⟩ := transfer hle.shows.finRev hs he ho hf ⟨K, σ, hr, hy, rfl⟩
  have hf' : Fits sem (Cfg.one T t c' p o) (E.part q) := fits_one_iff.mp hf
  obtain ⟨eq, hp⟩ := hv E D q t T o hs he ho hf' K' τ q' hr' i x r hy'
  exact ⟨eq, hi _ _ _ (known_result hw hs he hle.safe'.unfold.sup hf' hr' hy')
    (known_result hw hs he hle.safe.unfold.sup hf hr hy) hp⟩

end Proofs
end SSA.Refinement.Outbox
