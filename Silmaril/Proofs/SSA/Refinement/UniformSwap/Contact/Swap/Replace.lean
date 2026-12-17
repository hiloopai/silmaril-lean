module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Round

/-!
# Test a changed parent in the presence of the live children

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

variable (H : RunSquare M sem J J' sd c c' τ)

include H in
/-- Enlarge the reservation on one existing infinitely marked run.
New names on the run can be renamed as and when they are made. -/
theorem pad_inf {R : Finset 𝔸} (k : Known E D σ q) (apart : Disjoint R D)
    (h : Infs M sem E D σ q) : Infs M sem E (D ∪ R) σ q := by
  have w : (watch M sem E).Inf ((D, σ, q), ↑(∅ : Finset 𝔸)) := by
    by_contra fail
    obtain ⟨i, hi, _⟩ := exposed_of_blocked h fail
    exact Finset.notMem_empty i hi
  simpa only [List.prod_nil, one_smul] using Contact.infs_reserved H.hW H.hE H.hsem k.env k apart.symm []
    (by simp) (by simp) (by simp) (by simp) w

/-- A change of one live thread at a particular reservation.
Only preservation of soundness and one direction of marked transfer
are needed. G bounds the observer constants and the thread's ID/token. -/
abbrev Carries (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (G D V : Finset 𝔸) (u w : Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml) : Prop :=
  ∀ {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {σ : Cfg 𝔸 S W Fml Y} {t : 𝔸} {q : E.Q},
    E.Named G → t ∈ G → supp (σ.tok.val t) ⊆ G → σ.pool.val t = some (u, p) →
    Known E D σ q → Sound M sem E (D, σ, q) → Infs M sem E D σ q →
    Known E V (σ.setThr t w p) q ∧ Sound M sem E (V, σ.setThr t w p, q) ∧
      Infs M sem E V (σ.setThr t w p) q

include H in
theorem carries_of_equiv {G R : Finset 𝔸} {u w : Tree (thrSigF 𝔸 Fml S).R Y}
    (apart : Disjoint R D) (cmp : EquivRet M sem (D ∪ R) u w p) :
    Carries M sem G D (D ∪ R) u w p := by
  intro E _ σ t q _ _ _ thr k sound inf
  obtain ⟨_, _, _, fits⟩ := replace_start thr sound.here.fits
  have target := pad_inf H k apart inf
  let V := D ∪ R
  have larger : D ⊆ V := Finset.subset_union_left
  have known := k.mono larger
  have real := sound.mono larger
  have repl := cmp.1.shows.replace H.hW H.hM H.hE H.hI H.hsem cmp.1.valid'.sup (Finset.Subset.refl V)
    thr known real (stopOk_empty _)
  have ok := known.setThr thr cmp.2.valid.sup
  refine ⟨ok, ?_, repl.2.2.2 target⟩
  apply cmp.2.shows.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl V) cmp.2.valid
    (FMap.val_insert_self _ _ _) ok (fits w).2 (stopOk_empty _)
  rwa [Cfg.setThr_setThr, Cfg.setThr_self thr]

include H in
/-- Merge the actual suffix, change just the parent, then split
again. The merged pool must remain sound for the second split. -/
theorem replace_suffix {v : GState S E A} {R : Finset 𝔸} {x y : A} {i : Bool}
    (br : BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (D_R, σ, q))
    (flags : v.2.2.2 = true) (out : v.2.1.out.val t = some (.inr x, p))
    (free : v.2.1.pool.val t = none) (only : ∀ j ∈ v.2.1.out.dom, j = t)
    (side : ∀ w, let u := (v.2.2.1.1.setThr t w p).putTok t (v.2.1.tok.val t)
      BigJoin (u.part (E.part v.2.2.1.2.2)) u.slots g₁)
    (sound : Sound M sem E (D_R, σ, q)) (k : Known E D_R σ q)
    (sub : v.1 ⊆ D) {G : Finset 𝔸} (env : E.Named G) (id : t ∈ G) (tok : supp (σ.tok.val t) ⊆ G)
    (cmp : Carries M sem G D (D ∪ R) (Tree.dagger c x) (Tree.dagger c y) p)
    (yes : (sys M sem (E.loop M sem c fun _ => False)).Inf (next v D i t p g₁ (Tree.dagger c x))) :
    (sys M sem (E.loop M sem c fun _ => False)).Inf (next v (D ∪ R) i t p g₁ (Tree.dagger c y)) := by
  let u := Tree.dagger c x
  let w := Tree.dagger c y
  obtain ⟨thr, rfl, back⟩ := BRel.take (D₂ := D) (D_L := D) br out free only (side u)
  change σ.pool.val t = some (u, p) at thr
  have small := br.subD16.trans sub
  obtain ⟨_, _, _, fits⟩ := replace_start thr sound.here.fits
  have orig := back (fits _).2 sub (Finset.Subset.refl D)
  rw [Cfg.setThr_self thr] at orig
  have inf := (resume_merge H.hW H.hM).inf orig (goal_inf (.inl yes))
  let V := D ∪ R
  obtain ⟨_, sound', live⟩ := cmp env id tok thr (k.mono small) (sound.mono small) inf
  obtain ⟨_, _, forward⟩ := BRel.take (D₂ := V) (D_L := V) br out free only (side w)
  have rel := forward (fits w).2 (sub.trans Finset.subset_union_left) (Finset.Subset.refl V)
  have emp : ((v.2.1.dropOut t).dropTok t).out.dom = ∅ := by
    change (v.2.1.out.erase t).dom = ∅
    rw [FMap.dom_erase]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun j h => (Finset.mem_erase.mp h).1 (only _ (Finset.mem_erase.mp h).2)
  have tail := (resume_split_sound H.hW).inf (rel.frel emp sound') live
  have run := (inf_resume_iff (E := E) (F := fun _ => False)).mpr (Sys3.inf_apart_false_iff.mpr tail)
  unfold next
  rw [flags, Bool.true_or]
  exact (gate_open _).inf rfl run

variable {a : A} {b : A'}
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
/-- This prefix is still on the source side. Read it in the
combined pool to get soundness at the exact handoff. -/
theorem merged_prefix {m : ℕ} {v : GState S E A}
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (pre : (sys M sem (E.loop M sem c fun _ => False)).Reach
      (here E D σ t (Tree.rounds c m a) p g₁ q) v) :
    ∃ d ρ z, BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (d, ρ, z) ∧
      Sound M sem E (d, ρ, z) ∧ Known E d ρ z ∧
      (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) (d, ρ, z) := by
  have valid := H.toUnifHypR.valid_dagger hB.base hB.supL hB.memL
  have known := (hB.known.mono hB.sub).setThr hB.thr valid.sup
  have cmp := showsFin_unif_runs H.toUnifHypR H.round hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at cmp
  obtain ⟨_, _, _, fits⟩ := replace_start hB.thr hB.fits
  have sound := cmp.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) valid
    (FMap.val_insert_self _ _ _) known (fits _).2 (stopOk_empty _)
    (by rw [Cfg.setThr_setThr, Cfg.setThr_self hB.thr]; exact hB.sound.mono hB.sub)
  have br := split_brelD16 (d := Tree.go c) hB.thr hB.fits side (Finset.Subset.refl D) hB.ids (Tree.rounds c m a)
  rw [← Tree.dagger_rounds] at br
  obtain ⟨_, path, rfl⟩ := (gate_sim (E₀ := E.resume M sem (Tree.go c) fun _ => False) _).reach rfl pre
  obtain ⟨⟨d, ρ, z⟩, walk, rel⟩ := (resume_merge H.hW H.hM).reach br (reach_resume_iff.mp path)
  exact ⟨d, ρ, z, rel, sound.reach walk, Known.reach H.hW walk known, walk⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
