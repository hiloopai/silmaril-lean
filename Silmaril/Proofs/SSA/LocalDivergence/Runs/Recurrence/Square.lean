module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Pool.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Path
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Cover
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity

/-!
# Two autonomous obstructions on one named schedule

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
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

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
  (sq : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound I.Mt T.sem E (D, σ, q))

open Pool.PoolTraces
open Pool.RunLimit (EscapeAt Recurrent RecurrentAt)

namespace Proofs

include hf sq base sx sy mx my image ht hk hs in
theorem same_image_escape (yes : Infs I.Mt T.sem E D σ q)
    (no : ¬ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ∃ w : List (Letter E), ∃ f, Infs I.Mt T.sem (along D (some f : Tail E)) D σ ⟨q, w, 0⟩ ∧
      (∃ v K a, EscapeAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q w (some f) v K a) ∧
      (∃ v K a, EscapeAt I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q w (some f) v K a) := by
  let H := restrict_square he hi hw hl sq
  obtain ⟨_, _, start, fit⟩ := hk.split_at H.hW H.hM H.hE H.hI H.hsem hs.here.fits ht
  have st : HasStart I.sig X T.sem ∅ p := (HasStart.of_start (Finset.empty_subset _) start fit).cast
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have first := showsFin_unif_runs H.toUnifHypR H.round base (Machine.supports_ret_of_supp sx) ⟨⟨mx, st⟩, part⟩
  have last := reverse he hi hw hl sq base (Machine.supports_ret_of_supp sy) ⟨⟨my, st⟩, part⟩
  rw [← image] at last
  obtain ⟨ky, mid, endOk⟩ := same_image_sound he hi hw hl sq base sx sy mx my image ht hk hs
  let μ := σ.setThr t (Tree.dagger c' (τ x)) p
  have km : Known E D μ q := hk.setThr ht last.valid.sup
  have hm : μ.pool.val t = some (Tree.dagger c' (τ x), p) := FMap.val_insert_self _ _ _
  have notMid : ¬ Infs I.Mt T.sem E D μ q := by
    intro win
    have h := last.shows.replace H.hW H.hM H.hE H.hI H.hsem last.valid'.sup subset_rfl hm km mid (stopOk_empty _)
    exact no (by simpa only [μ, Cfg.setThr_setThr] using h.2.2.2 win)
  obtain ⟨w, f, trace⟩ := (infs_iff hk.env).mp yes
  let L := along D (some f : Tail E)
  let u : L.Q := ⟨q, w, 0⟩
  have go : ∀ z, Covers I.Mt T.sem L D σ u z → Covers I.Mt T.sem L D μ u z :=
    Pool.RunLimit.Proofs.covers_setThr H.hW H.hM H.hE H.hsem H.hI first ht
      (Pool.RunLimit.Proofs.known_along hk) (Pool.RunLimit.Proofs.sound_along hk.env hs) (stopOk_empty _)
  have both : ∀ z, Covers I.Mt T.sem L D σ u z →
      Covers I.Mt T.sem L D (σ.setThr t (Tree.dagger c y) p) u z := by
    intro z cov
    have h := Pool.RunLimit.Proofs.covers_setThr H.hW H.hM H.hE H.hsem H.hI last.shows.fin hm
      (Pool.RunLimit.Proofs.known_along km) (Pool.RunLimit.Proofs.sound_along hk.env mid) (stopOk_empty _) z (go z cov)
    simpa only [μ, Cfg.setThr_setThr] using h
  exact ⟨w, f, trace, Pool.RunLimit.Proofs.escape_of_covers H.hW H.hM H.hE H.hsem hf go km mid trace notMid,
    Pool.RunLimit.Proofs.escape_of_covers H.hW H.hM H.hE H.hsem hf both ky endOk trace no⟩

include hf sq base sx sy mx my image ht hk hs in
theorem same_image_of_recurrent
    (recurs : Recurrent I.Mt T.sem E D (σ.setThr t (Tree.dagger c' (τ x)) p) q ∨
      Recurrent I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q)
    (yes : Infs I.Mt T.sem E D σ q) : Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  by_contra no
  obtain ⟨_, _, _, ⟨_, _, _, a⟩, ⟨_, _, _, b⟩⟩ :=
    same_image_escape he hi hw hl hf sq base sx sy mx my image ht hk hs yes no
  exact recurs.elim a.not_recurrent b.not_recurrent

include hf sq base sx in
theorem equation_of_recurrent (mem : (x, p) ∈ Machine.namesPost J D)
    (recurs : RecurrentAt I.Mt T.sem D (Tree.dagger c' (τ x)) p) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  have arg := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sx
  rcases alternative he hi hw hl hf sq base arg mem with win | ⟨test, _⟩
  · exact win
  obtain ⟨E, _, V, q, t, L, o, sub, start, fits, yes, no⟩ := test
  let H := restrict_square he hi hw hl sq
  have st : HasStart I.sig X T.sem ∅ p := (HasStart.of_start sub start fits).cast.any
  have entry : (x, p) ∈ Machine.namesPost (admitted T J) D := ⟨⟨mem.1, st⟩, mem.2⟩
  have first := showsFin_unif_runs H.toUnifHypR H.round base arg entry
  have valid := (reverse he hi hw hl sq base arg entry).valid
  let ρ := Cfg.one L t (Tree.dagger c' (τ x)) p o
  have fit : Fits T.sem ρ (E.part q) := fits_one_iff.mp fits
  have km := start.known (valid.sup.mono (Finset.coe_subset.mpr sub))
  have ok := (valid.valid H.hW sub start (stopOk_empty _) fit).sound
  obtain ⟨w, f, trace⟩ := (infs_iff start.env).mp yes
  let P := along V (some f : Tail E)
  have named : Start P V L t p o ⟨q, w, 0⟩ :=
    ⟨PoolTraces.named start.env _, start.id, start.tbl, start.part, start.tok,
      fun π h => congrArg (fun z => Cursor.mk z w 0) (start.state π h)⟩
  have go := first.covers P V _ t L o sub named (stopOk_empty _) fits
  obtain ⟨_, _, _, path⟩ := Pool.RunLimit.Proofs.escape_of_covers H.hW H.hM H.hE H.hsem hf go km ok trace no
  exact (path.not_recurrent (recurs E V q t L o sub start fit)).elim

end Proofs
end SSA.Designated.Ref.RunLimit
