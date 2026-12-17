module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Compact
import Silmaril.Proofs.SSA.LocalDivergence.Cuts

/-!
# Transfer an autonomous suffix with no validity certificate for its siblings

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
variable (H : UnifHypR M sem J J' sd c c' τ)
  (sq : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)

include H sq in
private theorem compare_cut (n : ℕ) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n a) (Tree.cutOff c' (fun _ => ⊥) n (τ a)) p := by
  let k : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y := Sum.elim Tree.ret fun _ => ⊥
  have sup : FunSupports (↑sd : Set 𝔸) k := by
    rintro π _ (y | z)
    · exact Tree.smul_ret π y
    · exact Tree.smul_bot π
  have valid : ∀ V (x : Y ⊕ A') r, D ⊆ V →
      Supports (↑V : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, r) ∈ sumPost Set.univ (J' V) → ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) V (k x) r := by
    rintro V (y | z) r _ hx _
    · exact ValidRuns.ret (Machine.supports_ret_inl.mp hx) fun _ _ => trivial
    · exact (Machine.safeD_botRev (M := M) (sem := sem) _ _ _ _).validRuns
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have first := H.valid_rounds_rmap n base arg mem
  have second := H.valid_rounds' n base arg mem
  have eq : Tree.cutOff c (fun _ => ⊥) n a = Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) k :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : A' => ⊥).symm
  rw [eq]
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem sup base (LeRet.rounds_unif_runs H sq n base arg mem)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem sup base first valid)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem sup base second valid)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] in
private theorem finite_below (n : ℕ) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.cutOff c (fun _ => ⊥) n a) (Tree.dagger c a) p := by
  constructor
  · rintro E _ V q t T o _ _ _ _ _ _ ⟨emp, U, path⟩
    obtain ⟨_, reached, exactEnd⟩ := botCut_reach_one n path
    obtain rfl := exactEnd emp
    exact ⟨emp, U, reached⟩
  · rintro E _ V q t T o _ _ _ _ _ ⟨U, _, path⟩
    obtain ⟨_, reached, _⟩ := botCut_reach_one n path
    exact ⟨U, _, reached⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem diverges_cut (n : ℕ) (hd : (sys M sem E).Div (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c (fun _ => ⊥) n a) p, q) := by
  have self : PRel (BotCut c) Eq σ σ := by
    refine ⟨rfl, rfl, fun s => ?_, fun s => ?_, rfl⟩
    · cases σ.pool.val s with
      | none => exact .inl ⟨rfl, rfl⟩
      | some w =>
        refine .inr ⟨w, w, rfl, rfl, ?_, rfl⟩
        refine ⟨Tree.bind w.1 (Tree.ret ∘ Sum.inl), 0, ?_, ?_⟩ <;>
          simp only [Function.comp_apply, Tree.bind_assoc, Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
    cases σ.out.val s with
    | none => exact .inl ⟨rfl, rfl⟩
    | some w => exact .inr ⟨w, w, rfl, rfl, rfl, rfl⟩
  have cut : BotCut c (Tree.cutOff c (fun _ => ⊥) n a) (Tree.dagger c a) :=
    ⟨Tree.ret (.inr a), n, by rw [Tree.ret_bind]; rfl, by rw [Tree.ret_bind]; rfl⟩
  exact LocalDivergence.Proofs.approx_div (self.setThr t cut p) hd

private def frozen (E : Env 𝔸 W Fml Y) : Env 𝔸 W Fml Y := ⟨E.Q, E.part, fun _ _ _ _ _ _ => False⟩

private instance : MulAction (FinPerm 𝔸) (frozen E).Q := inferInstanceAs (MulAction (FinPerm 𝔸) E.Q)

include H sq in
/-- Pull soundness back from the actual target, then ask the order
about the singleton actor with an observer that cannot move. -/
theorem stationary (hf : FiniteOutcomes M) (base : sd ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (mem : (a, p) ∈ J D)
    (ht : σ.pool.val t = some (Tree.dagger c' (τ a), p))
    (hk : Known E D σ q) (sound : Sound M sem E (D, σ, q))
    (hd : (sys M sem E).Div (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Div (D, σ, q) := by
  have support : FunSupports (↑D : Set 𝔸) c' := fun π h => H.hcs' π fun i hi => h i (base hi)
  have name := supp_subset (Tree.supports_of_ret (supports_ret_image H.hτs base arg))
  refine limit_div H.hW H.hM H.hE H.hsem hf support name ht hk sound fun n => ?_
  let u := Tree.cutOff c (fun _ => ⊥) n a
  let ρ := σ.setThr t u p
  have cmp := compare_cut H sq n base arg mem
  have atHead : ρ.pool.val t = some (u, p) := FMap.val_insert_self _ _ _
  have known : Known E D ρ q := hk.setThr ht cmp.valid.sup
  obtain ⟨_, _, _, fit⟩ := replace_start ht sound.here.fits
  have fin : ShowsFinS M sem (fun _ => ∅) D u (Tree.dagger c' (τ a)) p :=
    let l := finite_below (D := D) (M := M) (sem := sem) (p := p) (c := c) (a := a) n
    let r := showsFin_unif_runs H sq base arg mem
    ⟨fun E _ U q i T o sub st sp f w z e => r.ends E U q i T o sub st sp (fits_one_iff.mp f) w z
        (l.ends E U q i T o sub st sp f w z e),
      fun E _ U q i T o sub st sp f z e => r.covers E U q i T o sub st sp (fits_one_iff.mp f) z
        (l.covers E U q i T o sub st sp f z e)⟩
  have here := fin.sound_back H.hW H.hM H.hE H.hI H.hsem (Finset.Subset.refl D) cmp.valid
    atHead known (fit _).2 (stopOk_empty _) (by simpa only [ρ, Cfg.setThr_setThr, Cfg.setThr_self ht] using sound)
  have en : (frozen E).Named D :=
    ⟨hk.env.part, fun _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  have kn : Known (frozen E) D ρ q := ⟨en, known.pool, known.state⟩
  have steps {x y} (hr : (sys M sem (frozen E)).Reach x y) : (sys M sem E).SReach x y :=
    Relation.ReflTransGen.mono (by
      rintro _ _ (st | ⟨_, mv⟩)
      · exact st
      cases mv with | mk _ no _ _ _ => exact no.elim) _ _ hr
  have safe : Sound M sem (frozen E) (D, ρ, q) := fun _ hr => by
    obtain ⟨a, b, c⟩ := (here.reach (steps hr).reach).here
    exact ⟨a, b, c⟩
  have r := ShowsLeS.replace H.hW H.hM H.hE H.hI H.hsem cmp.shows cmp.valid'.sup
    (Finset.Subset.refl D) atHead kn safe (stopOk_empty _)
  obtain ⟨_, _, path, tail⟩ := r.2.2.1 q ⟨_, _, .refl _, diverges_cut n hd⟩
  have whole := Sys.Div.of_sreach (steps path) tail
  rwa [show ρ = σ.setThr t u p from rfl, Cfg.setThr_setThr] at whole

end Proofs
end SSA.Pool.RunLimit
