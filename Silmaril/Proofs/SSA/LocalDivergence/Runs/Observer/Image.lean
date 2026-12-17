module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Pool.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Joined.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity

/-!
# Two inputs over the same image in a sound pool

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Q : Set (Y × Part 𝔸 W T.Fml)} {J : Set (X × Part 𝔸 W T.Fml)}
  {J' : Set (Z × Part 𝔸 W T.Fml)} {sc D : Finset 𝔸}
  {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z}
  {x : X} {p : Part 𝔸 W T.Fml}

variable {y : X} {E : Pool.Env 𝔸 W T.Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {σ : Cfg 𝔸 I.sig W T.Fml Y} {t : 𝔸} {q z : E.Q}

namespace Proofs

/-- Move every peer resource into a quiet observer to witness that
the invariant transport premise applies at this particular part. -/
private theorem hasStart_here {v : T.Tr Y} (ht : σ.pool.val t = some (v, p))
    (hk : Known E D σ q) (fit : Fits T.sem σ (E.part q)) : HasStart I.sig X T.sem ∅ p := by
  obtain ⟨g, _, fits, _⟩ := replace_start ht fit
  let U := D ∪ supp g
  have names := (hk.mono (show D ⊆ U from Finset.subset_union_left)).pool
  obtain ⟨id, _, part⟩ := Cfg.supports_thr names ht
  have state : Supports (↑U : Set 𝔸) g := supports_iff_supp.mpr Finset.subset_union_right
  have st : Start (Pool.Env.quiet 𝔸 W T.Fml Y) U σ.toTbl t p (σ.tok.val t) g :=
    ⟨Pool.Env.quiet_named U, id, Cfg.supports_tbl names, part,
      fun _ h => (Cfg.supports_tok names h).2, state⟩
  exact (HasStart.of_start (Finset.empty_subset _) st fits).cast

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
  (sq : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound I.Mt T.sem E (D, σ, q))

include sq base sx sy mx my image ht hk hs in
/-- First derive soundness of the projected pool by the reverse
order. Pull it back along finite comparison at the second input. -/
theorem same_image_sound :
    Known E D (σ.setThr t (Tree.dagger c y) p) q ∧
    Sound I.Mt T.sem E (D, σ.setThr t (Tree.dagger c' (τ x)) p, q) ∧
    Sound I.Mt T.sem E (D, σ.setThr t (Tree.dagger c y) p, q) := by
  let H := restrict_square he hi hw hl sq
  have st := hasStart_here (X := X) ht hk hs.here.fits
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have ax := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sx
  have ay := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sy
  have vx := reverse he hi hw hl sq base ax ⟨⟨mx, st⟩, part⟩
  have ey : (y, p) ∈ Machine.namesPost (admitted T J) D := ⟨⟨my, st⟩, part⟩
  have vy := H.toUnifHypR.valid_dagger base ay ey
  have back := showsFin_unif_runs H.toUnifHypR H.round base ay ey
  rw [← image] at back
  obtain ⟨_, _, _, fits⟩ := replace_start ht hs.here.fits
  have middle := vx.shows.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) vx.valid
    (FMap.val_insert_self _ _ _) (hk.setThr ht vx.valid.sup) (fits _).2 (stopOk_empty _)
    (by rwa [Cfg.setThr_setThr, Cfg.setThr_self ht])
  have known := hk.setThr ht vy.sup
  exact ⟨known, middle, back.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) vy
    (FMap.val_insert_self _ _ _) known (fits _).2 (stopOk_empty _) (by rwa [Cfg.setThr_setThr])⟩

include hf sq base sx mx ht hk hs in
theorem projection_divAt :
    DivAt I.Mt T.sem E D σ q z ↔ DivAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q z := by
  let H := restrict_square he hi hw hl sq
  have st := hasStart_here (X := X) ht hk hs.here.fits
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have mem : (x, p) ∈ Machine.namesPost (admitted T J) D := ⟨⟨mx, st⟩, part⟩
  have arg := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sx
  obtain ⟨_, middle, _⟩ := same_image_sound he hi hw hl sq base sx sx mx mx rfl ht hk hs
  refine ⟨Pool.RunLimit.divAt_setThr H.toUnifHypR H.round hf base arg mem ht hk middle, fun yes => ?_⟩
  have back := reverse he hi hw hl sq base arg mem
  have cmp := back.shows.replace H.hW H.hM H.hE H.hI H.hsem back.valid'.sup (Finset.Subset.refl D)
    (FMap.val_insert_self _ _ _) (hk.setThr ht back.valid.sup) middle (stopOk_empty _)
  simpa only [Cfg.setThr_setThr, Cfg.setThr_self ht] using cmp.2.2.1 z yes

include hf sq base sx sy mx my image ht hk hs in
theorem same_image_divAt :
    DivAt I.Mt T.sem E D σ q z ↔ DivAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q z := by
  obtain ⟨k, _, s⟩ := same_image_sound he hi hw hl sq base sx sy mx my image ht hk hs
  have left := projection_divAt (z := z) he hi hw hl hf sq base sx mx ht hk hs
  have right := projection_divAt (z := z) he hi hw hl hf sq base sy my (FMap.val_insert_self _ _ _) k s
  rw [← image, Cfg.setThr_setThr] at right
  exact left.trans right.symm

include hf sq base sx in
theorem equation_of_joinedBatches (joined : Pool.UniformSwap.JoinedBatches J c)
    (e : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  rcases alternative he hi hw hl hf sq base (Machine.supports_ret_of_supp sx) e with win | ⟨_, _, live⟩
  · exact win
  exact (joined.not_recurs live).elim

include hf sq base sx sy mx my image ht hk hs in
theorem same_image_infs (joined : Pool.UniformSwap.JoinedBatches J c) :
    Infs I.Mt T.sem E D σ q ↔ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have left := (equation_of_joinedBatches he hi hw hl hf sq base sx joined ⟨mx, part⟩).2.2
  have right := (equation_of_joinedBatches he hi hw hl hf sq base sy joined ⟨my, part⟩).2.2
  rw [image] at left
  let H := restrict_square he hi hw hl sq
  have there := left.1.trans right.2
  have back := right.1.trans left.2
  obtain ⟨k, _, s⟩ := same_image_sound he hi hw hl sq base sx sy mx my image ht hk hs
  refine ⟨(there.shows.replace H.hW H.hM H.hE H.hI H.hsem there.valid'.sup
    (Finset.Subset.refl D) ht hk hs (stopOk_empty _)).2.2.2, fun yes => ?_⟩
  have win := (back.shows.replace H.hW H.hM H.hE H.hI H.hsem back.valid'.sup
    (Finset.Subset.refl D) (FMap.val_insert_self _ _ _) k s (stopOk_empty _)).2.2.2 yes
  rwa [Cfg.setThr_setThr, Cfg.setThr_self ht] at win

end Proofs
end SSA.Designated.Ref.RunLimit
