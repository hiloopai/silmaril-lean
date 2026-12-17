module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Suffix

/-!
# Replay a finite observer prefix before changing the backedge

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
Generalized to a distinguished thread for (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {p : Part 𝔸 W Fml}

namespace Proofs
variable (H : UnifHypR M sem J J' sd c c' τ)
  (sq : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

private abbrev Gated (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool

private abbrev forgetFlag (v : Gated S E A) : Joined S E A := (v.1, v.2.1, v.2.2.1)

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] in
private theorem copy_peer (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    {x y : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A)}
    (rs : RsThr M sem E (Tree.go c) x B N l y) (no : ∀ i a r o, l ≠ .cont i (.inr a) r o) :
    RsThr M sem E (Sum.elim Tree.ret d) x B N l y := by
  cases rs with
  | thr same side => exact .thr same side
  | @resume pool old g q i x r o free absent prod =>
    cases x with
    | inl a => exact RsThr.resume (d := Sum.elim Tree.ret d) (z := .inl a) free absent prod
    | inr a => exact (no i a r o rfl).elim

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] in
/-- The gate blocks backedges throughout an unmarked prefix.
Replaying that prefix is independent of the feedback continuation. -/
private theorem ungate (silent : ∀ q B N l q', ¬ E.move q B N l true q')
    (d : A → Tree (thrSigF 𝔸 Fml S).R Y) {v w : Gated S E A} (off : v.2.2.2 = false)
    (path : (sys M sem (E.loop M sem c fun _ => False)).Reach v w) :
    (W3r M sem E (Sum.elim Tree.ret d)).joined.Reach (forgetFlag v) (forgetFlag w) := by
  induction path with
  | refl => exact .refl _
  | @tail y z pre st ih =>
    apply ih.tail
    rcases st with st | ⟨bit, mv⟩
    · cases st with | mk fit step fresh => exact .inl (.inl (.mk fit step fresh))
    have no : y.2.2.2 ≠ true :=
      loop_flag silent (fun _ h => h.elim) pre fun h => Bool.noConfusion (off.symm.trans h)
    cases mv with
    | mk fit action move fit' fresh =>
      obtain ⟨peer | env, _, gate⟩ := action
      · left
        right
        refine .mk fit ?_ move fit' fresh
        exact copy_peer d peer.1 (fun i a r o eq => (gate i a r o eq).elim no id)
      exact .inr ⟨bit, .mk fit env move fit' fresh⟩

include H sq in
private theorem silent_divAt (hf : FiniteOutcomes M) (silent : ∀ q B N l q', ¬ E.move q B N l true q')
    (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p)) (hk : Known E D σ q)
    (safe : Sound M sem E (D, σ.setThr t (Tree.dagger c' (τ a)) p, q))
    {z : E.Q} (yes : DivAt M sem E D σ q z) :
    DivAt M sem E D (σ.setThr t (Tree.dagger c' (τ a)) p) q z := by
  obtain ⟨_, _, _, fits⟩ := replace_start (FMap.val_insert_self _ _ _ :
    (σ.setThr t (Tree.dagger c' (τ a)) p).pool.val t = some (_, p)) safe.here.fits
  have fit : Fits sem σ (E.part q) := by
    simpa only [Cfg.setThr_setThr, Cfg.setThr_self ht] using (fits (Tree.dagger c a)).2
  have refl := LoopHypRuns.same_runs H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hcs H.hc H.hc
    (fun D x p s a m => LeR.refl ((H.hc D x p s a m).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)))
  have source := (showsFin_unif_runs H sq base arg mem).sound_back H.hW H.hM H.hE H.hI H.hsem
    (Finset.Subset.refl D) (H.valid_dagger base arg mem) ht hk fit (stopOk_empty _) safe
  have entry : BdrySound M sem E J J sd c id id t D D σ q a a p :=
    ⟨Finset.Subset.refl D, base, ht, hk, source, rfl, mem, mem, arg, arg⟩
  obtain ⟨g, side⟩ := split_sideD16 entry.thr fit
  obtain ⟨_, _, path, div⟩ := yes
  rw [← Cfg.setThr_self entry.thr] at path
  obtain ⟨n, pre⟩ := entry.prefix_runs (F := fun _ => False) refl side (fun _ _ _ h => h) false path
  obtain ⟨U, ρ, peer, _, gated, endpoint⟩ := pre n le_rfl
  let L := E.resume M sem (Tree.go c) fun _ => False
  let u := Tree.rounds c n a
  let start : Joined S E A := (D, Cfg.one σ.toTbl t u p (σ.tok.val t), σ.sansD16 t, g, q)
  let atGoal : Joined S E A := (U, ρ, peer)
  have original : (sys M sem L).Reach start atGoal := reach_resume_iff.mpr
    (ungate silent (Tree.dagger c) rfl gated)
  have changed : (W3r M sem E (switched c' τ)).joined.Reach start atGoal :=
    ungate silent (fun x => Tree.dagger c' (τ x)) rfl gated
  have named : L.Named D :=
    hk.env.resume H.hW H.hM H.hE H.hI H.hsem H.hcs.resume base (fun _ _ _ h => h)
  have ok := ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n base arg mem
  have begin := entry.start_of named (entry.sup_state side)
  have valid := ok.valid H.hW (Finset.Subset.refl D) begin (stopOk_empty _)
    (split_fitsD16 entry.thr fit side u)
  let hybrid := Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a
  let pool := σ.setThr t hybrid p
  have br : BRel sem E (switched c' τ) start (D, pool, q) :=
    split_brelD16 entry.thr fit side (Finset.Subset.refl D) entry.ids u
  obtain ⟨⟨V, w, z'⟩, walk, rel⟩ := (resume_merge H.hW H.hM).reach br changed
  have eq : z' = z := rel.q_eq.trans endpoint.q_eq
  subst z'
  have cmp := LeRet.unif_cutOff_runs H sq n base arg mem
  have head : pool.pool.val t = some (hybrid, p) := FMap.val_insert_self _ _ _
  have middle : Known E D pool q := hk.setThr ht cmp.valid.sup
  have sound := cmp.shows.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) cmp.valid
    head middle (by simpa only [Cfg.setThr_setThr] using (fits hybrid).2) (stopOk_empty _)
    (by simpa only [pool, Cfg.setThr_setThr] using safe)
  have tail := finish H sq hf (base.trans (reach_names original))
    (Known.reach H.hW original (begin.known ok.sup)) (valid.reach original)
    ((resume_split_sound H.hW).div endpoint div) rel
    (Known.reach H.hW walk middle) (sound.reach walk)
  have transfer := cmp.shows.replace H.hW H.hM H.hE H.hI H.hsem cmp.valid'.sup (Finset.Subset.refl D)
    head middle sound (stopOk_empty _)
  simpa only [pool, Cfg.setThr_setThr] using transfer.2.2.1 z ⟨V, w, walk, tail⟩

include H sq in
/-- Halt at the actual endpoint and project back after comparing the hybrid pools. -/
theorem divAt_setThr (hf : FiniteOutcomes M) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c a, p)) (hk : Known E D σ q)
    (safe : Sound M sem E (D, σ.setThr t (Tree.dagger c' (τ a)) p, q))
    {z : E.Q} (yes : DivAt M sem E D σ q z) :
    DivAt M sem E D (σ.setThr t (Tree.dagger c' (τ a)) p) q z := by
  let goal := fun _ : E.Q => True
  obtain ⟨U, ρ, path, tail⟩ := yes
  obtain ⟨b, _, hr⟩ := halt_reach (H := goal) path trivial
  have begin : Known (E.halt goal) D σ (q, b) :=
    ⟨hk.env.halt (fun _ _ _ _ => trivial), hk.pool, fun π fix => Prod.ext (hk.state π fix) rfl⟩
  obtain ⟨V, w, reached, win⟩ := silent_divAt H sq hf (E := E.halt goal)
    (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1) base arg mem ht begin (safe.halt b)
    (z := (z, true)) ⟨U, ρ, hr, halt_div true tail⟩
  obtain ⟨_, actual, rfl⟩ := (halt_sim goal).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl reached
  exact ⟨V, w, actual, (halt_sim goal).div rfl win⟩

include H sq in
/-- For a singleton, soundness of the target follows from validity on runs. -/
theorem divAt (hf : FiniteOutcomes M) {T : Tbl 𝔸 W Fml} {o : Option Fml} (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {z : E.Q} (yes : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q z) :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q z := by
  have target := H.valid_dagger' base (supports_ret_image H.hτs base arg) (H.hτJ _ _ _ mem)
  have safe := (target.valid H.hW (Finset.Subset.refl D) st (stopOk_empty _) (fits_one_iff.mp fit)).sound
  have hk := st.known (H.valid_dagger base arg mem).sup
  have win := divAt_setThr H sq hf base arg mem (FMap.val_single_self _ _) hk
    (by rwa [Cfg.setThr_oneD16]) yes
  rwa [Cfg.setThr_oneD16] at win

end Proofs
end SSA.Pool.RunLimit
