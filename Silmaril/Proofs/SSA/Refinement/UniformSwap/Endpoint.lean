module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Marks

/-!
# Recovering a hidden backedge at an exact terminal observation

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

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

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] in
/-- With no threads or results left, the result type and continuation
of the first component of a split pool are immaterial. -/
private theorem empty_reading {U : Finset 𝔸} {e : Peer S E}
    {v : Cfg 𝔸 S W Fml (Y ⊕ A)} {w : Cfg 𝔸 S W Fml (Y ⊕ A')}
    (h : PRel (Img τ) (ImgX τ) v w) (hp : v.pool.dom = ∅) (ho : v.out.dom = ∅)
    (hr : BRel sem E (Tree.go c') (U, w, e) (U, σ, q)) :
    BRel sem E (Tree.go c) (U, v, e) (U, σ, q) := by
  obtain ⟨y, z, hu, hz, hj, ids⟩ := hr
  change Unret w.out.dom w y at hu
  rw [h.out.dom_eq, ho] at hu
  obtain rfl := hu.eq_of_empty
  refine ⟨v, z, ?_, ?_, hj, ?_⟩
  · change Unret v.out.dom v v
    rw [ho]
    exact Unret.refl _
  · refine ⟨hz.tbl.trans h.tbl, hz.rest.trans h.rest, ?_, ?_, hz.tok.trans h.tok⟩
    · intro i
      have l := FMap.not_mem_dom_iff.mp (show i ∉ v.pool.dom by simp [hp])
      exact .inl ⟨l, hz.pool.none_left (h.pool.none_left l)⟩
    · intro i
      have l := FMap.not_mem_dom_iff.mp (show i ∉ v.out.dom by simp [ho])
      exact .inl ⟨l, hz.out.none_left (h.out.none_left l)⟩
  · change v.pool.dom ∪ v.out.dom ⊆ U
    simp [hp, ho]

variable (H : Square M sem J J' sd c c' τ)
  (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
  (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
  {m : ℕ}

include H hB side

/-- Freeze the projected feedback. `Ends` preserves the peer, its gate
flag, the table, residual part and projected outbox *exactly*. Only
the terminal set of known names can change. -/
theorem project_end {v : GState S E A}
    (pref : (sys M sem (Choose M sem E ∅ c τ fun _ => False)).Reach
      (here E D σ t (Tree.rounds c m a) p g₁ q) v)
    (emp : v.2.1.pool.dom = ∅) :
    ∃ U w, PRel (Img τ) (ImgX τ) v.2.1 w ∧
      (sys M sem (E.loop M sem c' fun _ => False)).Reach
        (here E D σ t (Tree.rounds c' m b) p g₁ q) (U, w, v.2.2) := by
  let F := fun _ : E.Q => False
  have sim := project_sim (M := M) (sem := sem) (E := E) (c := c) (τ := τ) (F := F) ∅
  obtain ⟨⟨V, w, e⟩, reach, _, rel, eq, _⟩ := sim.reach
    (u := here E D σ t (Tree.rounds c m a) p g₁ q)
    (v := here E D σ t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p g₁ q)
    ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩, trivial⟩ pref
  have e' : e = v.2.2 := Prod.ext eq.1.symm eq.2
  subst e
  have cmp := project_pool H hB (F := F) (fun _ _ _ h => h) side m (.inl rfl)
  obtain ⟨_, U, path⟩ := cmp.ends w v.2.2 ⟨rel.pool.dom_eq.trans emp, V, reach⟩
  refine ⟨U, w, rel, ?_⟩
  rcases (guess_agree (M := M) (sem := sem) (E := E) (d := Tree.go c')
    (Rs := GoesD16 ∅ c τ) (fun _ _ _ h => h) F (AtEnd F)).reach path with
    h | ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, ⟨_, _, no, _⟩, _⟩, _⟩
  · exact h
  · exact no.elim

/-- Consume the source result only *after* transferring the endpoint.
The actual source entry need not be guessable by a named observer. -/
theorem progress_of_end {v z : GState S E A} {x : A} {r g : Part 𝔸 W Fml} {i : Bool}
    (pref : (sys M sem (Choose M sem E ∅ c τ fun _ => False)).Reach
      (here E D σ t (Tree.rounds c m a) p g₁ q) v)
    (fl : v.2.2.2 = true) (emp : v.2.1.pool.dom = ∅)
    (out : v.2.1.out.val t = some (Sum.inr x, r)) (mem : (x, r) ∈ J)
    (edge : (sys M sem (E.loop M sem c fun _ => False)).move v i z)
    (eqz : z = next v z.1 i t r g (Tree.dagger c x))
    (fit : let y := (v.2.2.1.1.setThr t (Tree.dagger c x) r).putTok t (v.2.1.tok.val t)
      BigJoin (y.part (E.part v.2.2.1.2.2)) y.slots g)
    (tail : Goal (fun _ => False) (sys M sem (E.loop M sem c fun _ => False)) z) :
    Progress H E t D_R σ q := by
  obtain ⟨U, w, pr, path⟩ := project_end H hB side pref emp
  obtain ⟨s₁, s₂, ⟨D₃, ρ, e⟩, r₁, mark, r₂, br⟩ := marked_reach H hB side path fl
  have hr := (r₁.trans (Sys.Reach.move mark)).trans r₂
  have kg := GoodRev.reach hr hB.good
  have kn := Known.reach H.hW hr hB.known
  have sub : D₃ ⊆ U := BRel.subD16 br
  -- In the right-hand reading the projected parent is the sole result.
  obtain ⟨⟨y, p'⟩, ho, he, hp⟩ := pr.out.left out
  change y = Sum.inr (τ x) at he
  change p' = r at hp
  subst y p'
  have absent : w.pool.val t = none := FMap.not_mem_dom_iff.mp (by rw [pr.pool.dom_eq, emp]; simp)
  have pre := unpause pref
  have sr := safeD_roundsRev H.hcs H.hc m hB.base hB.supL hB.memL
  have kept := KeptRev.reach (E := E.loop M sem c fun _ => False) (sumPost_mono H.hJ) pre
    (kept_oneD16 (split_fitsD16 hB.thr hB.good.fits side _) sr)
  have dom : ∀ j ∈ w.out.dom, j = t := by
    rw [pr.out.dom_eq]
    intro j hj
    obtain ⟨⟨u, y⟩, h⟩ := FMap.mem_dom_iff.mp hj
    exact (kept.out j u y h).1
  -- Merge the right-hand prefix and replace only the main continuation.
  let V := z.1 ∪ U
  rw [← pr.tok] at fit
  obtain ⟨ht, qe, restore⟩ := BRel.take (D₂ := V) (D_L := V) br ho absent dom fit
  change ρ.pool.val t = some (Tree.dagger c' (τ x), r) at ht
  change e = v.2.2.1.2.2 at qe
  subst e
  obtain ⟨_, _, _, fits⟩ := replace_start ht kg.fits
  have hf := (fits (Tree.dagger c x)).2
  have merged := restore hf Finset.subset_union_right (Finset.Subset.refl V)
  rw [pr.tok] at merged
  have no : (v.2.1.out.erase t).dom = ∅ := by
    rw [FMap.dom_erase, ← pr.out.dom_eq]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      (Finset.mem_erase.mp hj).1 (dom j (Finset.mem_erase.mp hj).2)
  have same : BRel sem E (Tree.go c) (V, z.2.1, z.2.2.1)
      (V, ρ.setThr t (Tree.dagger c x) r, v.2.2.1.2.2) := by
    rw [eqz]
    exact empty_reading ((pr.dropOut t).dropTok t) emp no merged
  -- A common known set suffices for this cut. Future allocations may
  -- be renamed step by step, without fixing an infinite permutation.
  have hF : Invariant sd (fun _ : E.Q => False) := fun _ _ _ h => h
  have kv := Known.reach H.hW pre (roundKnown H hB H.hcs hF side sr.supports)
  have kz := Known.reach H.hW (Sys.Reach.move edge) kv
  have more := more_sim H.hW H.hE H.hsem kz.env V
  have rel := moreRel_one kz (show z.1 ⊆ V from Finset.subset_union_left)
  have inf : (sys M sem (E.loop M sem c fun _ => False)).Inf z := by
    rcases tail with h | ⟨_, _, no, _⟩
    · exact h
    · exact no.elim
  have suffix := more.inf rel inf
  have vz : v.1 ⊆ V := (reach_names (Sys.Reach.move edge)).trans Finset.subset_union_left
  obtain ⟨_, hx, rp⟩ := Cfg.supports_out kv.pool out
  have sx : Supports (↑V : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 fun π hπ => Sum.inr.inj ((supports_iff_supp.mpr (hx.trans vz)) π hπ)
  have base := (hB.base.trans (reach_names pre)).trans vz
  have mx : (x, r) ∈ Machine.namesPost J V := ⟨mem, rp.trans vz⟩
  exact .inr ⟨s₁, s₂, _, V, x, τ x, r, r₁, mark, r₂,
    ⟨sub.trans Finset.subset_union_right, base, ht, kn, kg, rfl, mx, H.hτJ _ _ _ mx,
      sx, supports_ret_image H.hτs base sx⟩,
    (resume_merge H.hW H.hM).inf same (goal_inf (.inl suffix))⟩

end Proofs

end SSA.Pool.UniformSwap
