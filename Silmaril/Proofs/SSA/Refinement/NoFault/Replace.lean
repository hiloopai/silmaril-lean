module

public import Silmaril.Proofs.SSA.Refinement.NoFault.Four
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms

/-! P3 for **Neel Krishnaswami**’s *ssa-v2*, `notes/concurrent/refinement.md` §4.11.
Adapts Silmaril’s tested replacement proof to his proposed run invariant.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

private theorem pull {U V : Type*} {L : Sys U} {K : Sys V} {R : U → V → Prop}
    (sim : L.Sim K R) {u : U} {v : V} (h : R u v) (hv : Disabled K v) : Disabled L u := by
  rintro _ (hs | ⟨b, hm⟩)
  · obtain ⟨v', hv', _⟩ := sim.step _ _ _ h hs
    exact hv v' (.inl hv')
  · obtain ⟨b', v', hv', _⟩ := sim.move _ _ _ _ h hm
    exact hv v' (.inr ⟨b', hv'⟩)

private theorem disabled_apart {U : Type*} (L : Sys3 U) (F : U → Prop) (u : U) :
    Disabled (L.apart F) u ↔ Disabled L.joined u := by
  simp only [Disabled, Sys3.apart_tr_iff]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hE hsem in
private theorem grow {D' : Finset A} (hk : Known E D σ q) (hd : D ⊆ D') :
    Disabled (sys M sem E) (D, σ, q) ↔ Disabled (sys M sem E) (D', σ, q) :=
  ⟨pull fewer_sim ⟨hd, rfl⟩,
    pull (more_sim hW hE hsem hk.env D') (moreRel_one hk hd)⟩

include hW hM hE hsem in
/-- Merging can forget names. Grow them back before using the forward simulation. -/
private theorem joint {D' : Finset A} {ρ : Cfg A S W F X}
    {y : Cfg A S W F X × Part A W F × E.Q} (hk : Known E D σ q)
    (hg : Free M sem E (D, σ, q)) (hj : JRel sem E (D, σ, q) (D', ρ, y)) :
    Disabled (sys M sem E) (D, σ, q) ↔
      Disabled (sys M sem (E.beside M sem (fun _ => True))) (D', ρ, y) := by
  rw [sys_beside]
  refine Iff.trans ?_ (disabled_apart (W3 M sem E) (fun _ => True) (D', ρ, y)).symm
  constructor
  · exact pull (merge_sim hW hM) hj
  · intro h
    obtain ⟨hs, hj'⟩ := hj.grow
    exact (grow hW hE hsem hk hs).2
      (pull (NoFault.split_sim hW) ⟨hj', rfl, hk.mono hs, hg.more hs⟩ h)

include hW hM hE hI hsem in
theorem replace (hf : Factors tests) (h : NoFault.Order M sem tests Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hg : Free M sem E (D, σ, q)) (hg' : Free M sem E (D, σ.setThr t c' p, q))
    (ho : StopOk sem Sp (σ.tok.val t)) :
    PoolOrder M sem tests E D σ (σ.setThr t c' p) q := by
  refine ⟨replace_four hW hM hE hI hsem h.shows hd ht hk hfit hg (h.right.supports.mono hd) ho, ?_⟩
  -- The same starting split as in Krishnaswami's LeS.replace.
  obtain ⟨g, side, fit, rest⟩ := replace_start ht hfit
  let β := (((σ.dropThr t).dropTok t).withTbl Tbl.nil)
  let B := E.beside M sem (fun _ => True)
  let y : B.Q := (β, g, q)
  let one := fun d : Tree (thrSigF A F S).R X => Cfg.one σ.toTbl t d p (σ.tok.val t)
  obtain ⟨tid, hc, hp⟩ := Cfg.supports_thr hk.pool ht
  have hβ : Supports (↑D : Set A) β := Cfg.supports_withTbl
    (Cfg.supports_dropTok (Cfg.supports_dropThr hk.pool tid) tid) Tbl.supports_nil
  have hs : Start B D σ.toTbl t p (σ.tok.val t) y :=
    ⟨hk.env.beside hW hM hE hI hsem (fun _ _ _ _ => trivial), tid, Cfg.supports_tbl hk.pool,
      hp, fun _ hQ => (Cfg.supports_tok hk.pool hQ).2,
      supports_pair hβ (supports_pair (Cfg.supports_prod hβ
        (supports_iff_supp.mpr (hk.env.supp_part (Finset.Subset.refl _) hk.state)) side) hk.state)⟩
  have hto : t ∉ σ.out.dom :=
    Finset.disjoint_left.mp hfit.choose_spec.out (FMap.mem_dom_of_eq_some ht)
  have hj : JRel sem E (D, σ, q) (D, one c, y) :=
    .mk (Split.start ht hto) side hfit (Finset.Subset.refl _) (Cfg.ids_subset hβ)
  have hj' : JRel sem E (D, σ.setThr t c' p, q) (D, one c', y) :=
    .mk (rest c').1 side (rest c').2 (Finset.Subset.refl _) (Cfg.ids_subset hβ)
  have hc' : Supports (↑D : Set A) c' := h.right.supports.mono hd
  rintro P hP q' ⟨D₁, τ, hr, live, nb, test⟩
  obtain ⟨⟨D₂, ρ, β', g', q₂⟩, run, j, _, good⟩ :=
    (NoFault.split_sim hW).reach ⟨hj, rfl, hk, hg⟩ hr
  have flag := joint hW hM hE hsem good.1 good.2 j
  cases j with
  | mk sp _ _ _ _ =>
    let z : B.Q := (β', g', q')
    have run₁ : (sys M sem B).Reach (D, one c, y) (D₂, ρ, z) := reach_beside_iff.mpr run
    rw [flag] at test
    -- Specify what the matched component guarantees at any merge with this sibling.
    obtain ⟨D₃, ρ', run₂, matched⟩ : ∃ D₃ ρ', (sys M sem B).Reach (D, one c', y) (D₃, ρ', z) ∧
        ∀ τ', Split τ' ρ' β' → τ'.pool.dom ≠ ∅ ∧ ¬ τ'.AtBot ∧
          P τ' (Disabled (sys M sem B) (D₃, ρ', z)) := by
      by_cases he : ρ.pool.dom = ∅
      · obtain ⟨_, D₃, run₂⟩ := h.shows.ends B D y t _ _ hd hs ho fit ρ z ⟨he, _, run₁⟩
        refine ⟨D₃, ρ, run₂, fun τ' sp' => ?_⟩
        rw [sp'.func sp]
        have k₁ := Known.reach hW run₁ (hs.known hc)
        have k₂ := Known.reach hW run₂ (hs.known hc')
        have eqv := (grow hW hE hsem k₁ (D' := D₂ ∪ D₃) Finset.subset_union_left).trans
          (grow hW hE hsem k₂ Finset.subset_union_right).symm
        exact ⟨live, nb, (congrArg (P τ) (propext eqv)).mp test⟩
      · obtain ⟨R, hR, equiv⟩ := hf P hP β'
        have src : At M sem R B D (one c) y z :=
          ⟨D₂, ρ, run₁, he, fun hb => nb (sp.atBot_iff.mpr (.inl hb)),
            (equiv _ _ _ sp).mp test⟩
        obtain ⟨D₃, ρ', run₂, hl, hn, test'⟩ := (h.pool B D y t _ _ hd hs ho fit).extra R hR z src
        refine ⟨D₃, ρ', run₂, fun τ' sp' => ⟨?_, ?_, (equiv _ _ _ sp').mpr test'⟩⟩
        · exact ((Finset.nonempty_iff_ne_empty.mpr hl).mono sp'.pool.dom_left).ne_empty
        · intro hb
          exact (sp'.atBot_iff.mp hb).elim hn (fun h₂ => nb (sp.atBot_iff.mpr (.inr h₂)))
    obtain ⟨⟨D₄, τ', q₄⟩, hr', j'⟩ := (merge_sim hW hM).reach hj' (reach_beside_iff.mp run₂)
    have flag' := joint hW hM hE hsem (Known.reach hW hr' (hk.setThr ht hc'))
      (hg'.reach hr') j'
    dsimp only [z] at j'
    cases j' with
    | mk sp' _ _ _ _ =>
      refine ⟨D₄, τ', hr', ?_⟩
      rw [flag']
      exact matched τ' sp'

end SSA.Refinement.NoFault.Proofs
