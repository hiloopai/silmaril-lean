module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Image
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Extract
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Descendants.Extract

/-!
# Changing the feedback value by induction on live contacts

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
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

open UniformSwap.Contact.Descendants

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
  (sq : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound I.Mt T.sem E (D, σ, q))

namespace Proofs

include hf sq in
private theorem persistent {v : X × Part 𝔸 W T.Fml} (bad : Lost T J sc c c' τ v) :
    SeparatingChain T J sc c c' τ v := by
  obtain ⟨x, a, m, ctx, path, tests⟩ := chain _ bad (lost_step he hi hw hl hf sq)
  refine ⟨x, a, m, ctx, path, fun i => ?_⟩
  obtain ⟨mem, _, bound, E, act, U, q, t, L, o, sub, st, fit, yes, no⟩ := tests i
  have start : HasStart I.sig X T.sem ∅ (x i).2 := (HasStart.of_start (Finset.empty_subset _) st fit).cast
  exact ⟨mem, ((path.path i).mem (restrict_square he hi hw hl sq) ⟨mem, start⟩).1,
    E, act, U, q, t, L, o, bound.trans sub, st, fit, yes, no⟩

include hf sq base sx in
theorem equation_or_chain (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    (¬ Founded I.Mt T.sem sc c τ (x, p) ∧ SeparatingChain T J sc c c' τ (x, p)) := by
  rcases alternative he hi hw hl hf sq base (Machine.supports_ret_of_supp sx) mem with win | ⟨test, _⟩
  · exact .inl win
  have bad : Lost T J sc c c' τ (x, p) := ⟨mem.1, D, Finset.union_subset base sx, test⟩
  exact .inr ⟨not_founded _ bad (lost_step he hi hw hl hf sq), persistent he hi hw hl hf sq bad⟩

include hf sq base sx in
theorem equation_of_founded (acc : Founded I.Mt T.sem sc c τ (x, p)) (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  (equation_or_chain he hi hw hl hf sq base sx mem).resolve_right fun bad => bad.1 acc

include hf sq base sx sy mx my image ht hk hs in
theorem failure_chain (yes : Infs I.Mt T.sem E D σ q)
    (no : ¬ Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q) :
    ¬ Founded I.Mt T.sem sc c τ (x, p) ∧ SeparatingChain T J sc c c' τ (x, p) := by
  let H := restrict_square he hi hw hl sq
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have st := hasStart_here (X := X) ht hk hs.here.fits
  apply (equation_or_chain he hi hw hl hf sq base sx ⟨mx, part⟩).resolve_left
  intro eq
  have left := eq.2.2.1
  have right := reverse he hi hw hl sq base (Machine.supports_ret_of_supp sy) ⟨⟨my, st⟩, part⟩
  rw [image] at left
  have there := left.trans right
  exact no ((there.shows.replace H.hW H.hM H.hE H.hI H.hsem there.valid'.sup
    (Finset.Subset.refl D) ht hk hs (stopOk_empty _)).2.2.2 yes)

include hf sq base sx sy mx my image ht hk hs in
theorem founded_infs (acc : Founded I.Mt T.sem sc c τ (x, p)) (yes : Infs I.Mt T.sem E D σ q) :
    Infs I.Mt T.sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  by_contra no
  exact (failure_chain he hi hw hl hf sq base sx sy mx my image ht hk hs yes no).1 acc

universe r

variable {α : Type r} [Preorder α] [WellFoundedLT α]
  {f : X × Part 𝔸 W T.Fml → α} {s : X × Part 𝔸 W T.Fml → Finset 𝔸}

include sq in
theorem founded_of_rank (rank : Rank I.Mt T.sem sc c τ J f s) (mem : (x, p) ∈ J) :
    Founded I.Mt T.sem sc c τ (x, p) := by
  by_cases st : HasStart I.sig X T.sem ∅ p
  · let H := restrict_square he hi hw hl sq
    exact Rank.founded H (rank.restrict fun _ h => h.1) ⟨mem, st⟩
  apply founded
  intro a path ctx
  have impossible : ∀ {w}, After I.Mt T.sem sc c (x, p) w → ¬ HasStart I.sig X T.sem ∅ w.2 := by
    intro w path
    induction path with
    | refl => exact st
    | tail _ e ih =>
      rcases e with ⟨_, _, _, _, _, _, _, _, _, start, fit, _⟩ | ⟨π, _, rfl⟩
      · exact (ih (HasStart.of_start (Finset.empty_subset _) start fit).cast).elim
      intro h
      have back := h.smul (D' := ∅) T.sem_smul π⁻¹
      rw [Prod.smul_snd, inv_smul_smul] at back
      exact ih back
  let _ := ctx.action
  exact (impossible path (HasStart.of_start (Finset.empty_subset _) ctx.start ctx.fits).cast).elim

end Proofs
end SSA.Designated.Ref.RunLimit
