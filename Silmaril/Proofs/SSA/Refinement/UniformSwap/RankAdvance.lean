module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankCommute
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankCompose

/-!
# Taking a local instruction before any observer marks

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

variable {T : Tbl 𝔸 W Fml} {o : Option Fml} {i : S.Kind} {a₀ : S.Arg i}
  {f : (thrSigF 𝔸 Fml S).R ⟨.inl i, a₀⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
  {bit : Bool} {x y : LiveState S E}
  (loc : M.LocalAct ⟨i, a₀⟩)
  (kn : Known E D (Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o) q)
  (gd : GoodRev M sem D (Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o) (E.part q))

variable (branch : LocalDivergence.FiniteBranching M sem Y)
  (total : ∀ g w, Join p.1 g w → M.step ⟨i, a₀⟩ w ≠ some ∅)

include hW hM hE hI hsem loc branch total kn gd in
/-- Exchange the instruction with a marked move without changing
the bit. At an arbitrary conjunction one successor must work for
every member. Use maximality modulo the *current* known names. -/
theorem advance_one_test (k : Test.{u})
    (yes : Pass (sys M sem E) k (D, Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o, q)) :
    ∃ w, SStep M sem E t (D, Cfg.one T t (Tree.node ⟨.inl i, a₀⟩ f) p o, q) w ∧
      Pass (sys M sem E) k w := by
  let c : Tree (thrSigF 𝔸 Fml S).R Y := Tree.node ⟨.inl i, a₀⟩ f
  let U := sys M sem E
  let Init := fun x : LiveState S E =>
    Known E x.1 x.2.1 x.2.2 ∧ GoodRev M sem x.1 x.2.1 (E.part x.2.2) ∧
      ∃ T, x.2.1 = Cfg.one T t c p o
  have stay {x z bit} (h : Init x) (m : U.move x bit z) : Init z := by
    rcases x with ⟨D, σ, q⟩
    obtain ⟨known, good, T, rfl⟩ := h
    refine ⟨known.move m, m.goodRev good, ?_⟩
    cases m with
    | mk _ _ action _ _ =>
      obtain ⟨_, eq, _⟩ := move_one_tree action
      exact ⟨_, eq⟩
  have swap {x z w bit} (h : Init x) (m : U.move x bit z) (step : SStep M sem E t z w) :
      ∃ v v', SStep M sem E t x v ∧ U.move v bit v' ∧ Sys.MarkRank.Below U w U v' := by
    rcases x with ⟨D, σ, q⟩
    obtain ⟨known, good, T, rfl⟩ := h
    exact commute_base hW hE hI hsem loc known good m step
  suffices ∀ (k : Test.{u}) x, Pass U k x → Init x → ∃ w, SStep M sem E t x w ∧ Pass U k w from
    this k _ yes ⟨kn, gd, T, rfl⟩
  intro l
  induction l with
  | all I ks ih =>
    rintro ⟨D, σ, q⟩ ok h
    obtain ⟨known, good, T, rfl⟩ := h
    obtain ⟨_, e, _⟩ := advance_fin_sound_noAct hW hE hI hM hsem loc known (GoodRev.sound good)
      (FMap.val_single_self ..) total (Φ := fun _ => True) (d := false)
      (fun _ _ _ => .inr (fun _ => trivial)) (fun _ _ _ _ _ => trivial)
      ⟨_, .refl _, trivial, by simp⟩
    obtain ⟨w, hw, cmp⟩ := step_max hE hsem branch known good ⟨_, e⟩
    refine ⟨w, hw, fun j => ?_⟩
    obtain ⟨v, hv, pass⟩ := ih j _ (ok j) ⟨known, good, T, rfl⟩
    exact cmp v hv _ pass
  | more l ih =>
    rintro x ⟨v, z, path, mark, rest⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro h
      obtain ⟨_, step, pass⟩ := ih _ rest (stay h mark)
      obtain ⟨w, w', e, m, cmp⟩ := swap h mark step
      exact ⟨w, e, w, w', .refl _, m, cmp l pass⟩
    | @head x y edge path follow =>
      intro h
      rcases edge with e | ⟨_, m⟩
      · refine ⟨y, ?_, v, z, path, mark, rest⟩
        rcases x with ⟨D, σ, q⟩
        obtain ⟨_, _, T, rfl⟩ := h
        cases e with
        | mk fit step fresh =>
          obtain rfl := Finset.mem_singleton.mp step.mem_pool
          obtain ⟨_, _, _, _, _, big, hj, act, after, rfl, rfl⟩ :=
            step.base_inv (FMap.val_single_self ..)
          obtain rfl := join_func hj (fit.thr_join (FMap.val_single_self ..) big)
          exact .mk fit (FMap.val_single_self ..) big hj act after fresh
      · obtain ⟨_, step, pass⟩ := follow (stay h m)
        obtain ⟨w, _, e, mv, cmp⟩ := swap h m step
        exact ⟨w, e, pre _ (.move mv) (cmp _ pass)⟩

include hW hM hE hI hsem loc branch total in
/-- Isolate the actor, treating the live siblings and resumption as
part of the observer. Take the chosen outcome in the original pool. -/
theorem advance_test (known : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (ht : σ.pool.val t = some (Tree.node ⟨.inl i, a₀⟩ f, p)) (k : Test.{u})
    (yes : Pass (sys M sem E) k (D, σ, q)) :
    ∃ w, SStep M sem E t (D, σ, q) w ∧ Pass (sys M sem E) k w := by
  let c : Tree (thrSigF 𝔸 Fml S).R Y := Tree.node ⟨.inl i, a₀⟩ f
  let d : Y → Tree (thrSigF 𝔸 Fml S).R Y := Tree.ret
  have ds : FunSupports (↑D : Set 𝔸) d := fun π _ z => Tree.smul_ret π z
  let R := E.resume M sem d fun _ => False
  obtain ⟨g, side⟩ := split_sideD16 ht good.fits
  have st := start_split hW hM hE hI hsem ht known side ds (Finset.Subset.refl _)
  have eq : σ.setThr t (Tree.bind c d) p = σ := by
    rw [show d = Tree.ret from rfl, Tree.bind_ret, Cfg.setThr_self ht]
  have fr := split_frelD16 ht good.fits side (Cfg.ids_of_supportsD16 known.pool) c
    (show GoodRev M sem D (σ.setThr t (Tree.bind c d) p) (E.part q) by rw [eq]; exact good)
  rw [eq] at fr
  have snd := (pass_resume k).mpr (of_wsim (resume_splitRev hW) fr k yes)
  have safe := good.safe t _ _ ht
  have k₀ := st.known safe.supports
  have g₀ := good_one_of_safeDRev safe (Finset.Subset.refl _) (stopOk_stopPost σ t)
    (split_fitsD16 ht good.fits side c)
  obtain ⟨_, first, pass⟩ := advance_one_test hW hM hE hI hsem loc k₀ g₀ branch total k snd
  have k₁ := k₀.step hW first.step
  obtain ⟨z, e, B, b, w, h, _, _, split, act, after, fresh, rfl⟩ :=
    first.inv (FMap.val_single_self ..)
  have dis := fresh.mono_right Finset.subset_union_left
  obtain ⟨z₀, wf⟩ := good.fits
  obtain ⟨G, edge, _, _, _⟩ := SStep.front hW hI hsem loc known wf ht (local_out safe split act after dis) dis
  rw [Cfg.one_setThr'] at k₁ pass
  let ρ := σ.setThr t (f b) (h, p.2)
  have same : ρ.sansD16 t = σ.sansD16 t := by
    unfold ρ Cfg.sansD16 Cfg.setThr Cfg.dropThr
    simp only [fmap_erase_insert_self]
  have hρ : ρ.pool.val t = some (f b, (h, p.2)) := FMap.val_insert_self ..
  have br := split_brelD16 (d := d) hρ (edge.step.goodRev good).fits (same.symm ▸ side)
    (Finset.Subset.refl G) (Cfg.ids_of_supportsD16 (known.step hW edge.step).pool) (f b)
  rw [same, show d = Tree.ret from rfl, Tree.bind_ret, Cfg.setThr_self hρ] at br
  have moved := known_below hW hE hsem k₁ G k pass
  exact ⟨_, edge, of_wsim (resume_merge hW hM) br k ((pass_resume k).mp moved)⟩

end Proofs

end SSA.Pool.UniformSwap
