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

end Proofs

end SSA.Pool.UniformSwap
