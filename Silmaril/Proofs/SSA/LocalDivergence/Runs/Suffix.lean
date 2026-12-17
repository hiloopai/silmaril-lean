module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Handoff
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Fixed

/-!
# Switch the continuation only after reaching the endpoint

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

/-- The finite batch uses the source's state space. Only the
continuation after that batch is changed. -/
noncomputable abbrev switched (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') :
    Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y := Sum.elim Tree.ret fun a => Tree.dagger c' (τ a)

include H sq in
/-- The future is autonomous. At a change of continuation the
unprojected backedge is still present, so its private support is
available without a guess by a named environment. -/
theorem finish (hf : FiniteOutcomes M) {x : Joined S E A}
    (base : sd ⊆ x.1)
    (allKnown : Known (E.resume M sem (Tree.go c) (fun _ => False)) x.1 x.2.1 x.2.2)
    (allValid : Valid M sem (E.resume M sem (Tree.go c) (fun _ => False))
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t x)
    (yes : (W3r M sem E (Tree.go c)).joined.Div x)
    (br : BRel sem E (switched c' τ) x (D, σ, q))
    (known : Known E D σ q) (sound : Sound M sem E (D, σ, q)) :
    (sys M sem E).Div (D, σ, q) := by
  let L := E.resume M sem (Tree.go c) (fun _ => False)
  let merge := resume_merge (E := E) (sem := sem) (d := switched c' τ) H.hW H.hM
  rcases first_change (L := (W3r M sem E (Tree.go c)).joined)
    (R := (W3r M sem E (switched c' τ)).joined) (fun _ h => h) yes with win | other
  · exact merge.div br win
  obtain ⟨v, w, left, right, step, change, div⟩ := other
  obtain ⟨i, a, r, g, out, prod, eq⟩ := changed_step step change
  have path : (sys M sem L).Reach x v := reach_resume_iff.mpr left.reach
  have edge : (sys M sem L).Reach v w := reach_resume_iff.mpr (Sys.Reach.step step)
  have kept := allValid.reach path
  obtain ⟨rfl, inv⟩ := kept.here.2.out i _ _ out
  have absent : v.2.1.pool.val i = none := by
    obtain ⟨_, fit⟩ := kept.sound.here.fits
    exact FMap.not_mem_dom_iff.mp fun h => Finset.disjoint_left.mp fit.out h (FMap.mem_dom_of_eq_some out)
  have only : ∀ j ∈ v.2.1.out.dom, j = i := by
    intro j hj
    obtain ⟨⟨z, p⟩, h⟩ := FMap.mem_dom_iff.mp hj
    exact (kept.here.2.out j z p h).1
  obtain ⟨id, name, _⟩ := Cfg.supports_out (Known.reach H.hW path allKnown).pool out
  have sub := reach_names edge
  have gone : Gone i w := by
    rw [eq]
    exact ⟨sub id, absent, FMap.val_erase_self _ _⟩
  have tail : (W3r M sem E (switched c' τ)).joined.Div w :=
    after_take ((kept.reach edge).noOut gone) div
  -- Undo the pending return in the combined pool. Its siblings
  -- already carry the switched continuation.
  obtain ⟨⟨U, u, z⟩, hr, rel⟩ := merge_steps merge br right
  obtain ⟨head, rfl, resume⟩ := BRel.take (D₂ := w.1) (D_L := w.1) rel out absent only prod
  have real := sound.reach hr.reach
  obtain ⟨_, _, _, fits⟩ := replace_start head real.here.fits
  have input : BRel sem E (switched c' τ) w (w.1, u.setThr i (Tree.dagger c a) r, v.2.2.2.2) := by
    conv_lhs => rw [eq]
    exact resume (fits _).2 sub (Finset.Subset.refl _)
  have smaller := rel.names.trans sub
  have arg : Supports (↑w.1 : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    supports_ret_selfD16 fun π fix => Sum.inr.inj ((supports_iff_supp.mpr (name.trans sub)) π fix)
  have good := stationary H sq hf ((base.trans (reach_names path)).trans sub) arg
    (H.hJ _ _ sub inv) head ((Known.reach H.hW hr.reach known).mono smaller)
    (real.mono smaller) (merge.div input tail)
  exact Sys.Div.of_sreach hr (fewer_sim.div (u := (w.1, u, v.2.2.2.2)) ⟨smaller, rfl⟩ good)

end Proofs
end SSA.Pool.RunLimit
