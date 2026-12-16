module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Norm
import Silmaril.Proofs.SSA.Refinement.Context.Back

/-! Resumption for Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ τ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u w : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {q' : E.Q}

theorem seq_dead (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (ple : Observations.PoolOrder M sem {Observations.dead} (E.resume M sem d fun _ => False) D σ τ x)
    (left : FRelOf sem E (Sound M sem E) d u (D, σ, x)) (right : BRel sem E d (D, τ, x) w)
    (startSound : Sound M sem (E.resume M sem d fun _ => False) (D, σ, x))
    (startSound' : Sound M sem (E.resume M sem d fun _ => False) (D, τ, x))
    (kn : Known (E.resume M sem d fun _ => False) D τ x)
    (known : Known E w.1 w.2.1 w.2.2) (free : NoFault.Free M sem E w)
    (hit : StuckAt M sem E u.1 u.2.1 u.2.2 q') :
    StuckAt M sem E w.1 w.2.1 w.2.2 q' := by
  obtain ⟨K, η, run, live, dead⟩ := hit
  obtain ⟨v, path, rel⟩ := (resume_split_sound hw).reach left run
  obtain ⟨⟨L, ρ, ζ, g, q⟩, tail, paired, joint⟩ := split_dead hw hm rel dead
  have e : q' = q := paired.q_eq
  subst q
  let E' := E.resume M sem d fun _ => False
  let y := (ζ, g, q')
  have hr : (sys M sem E').Reach (D, σ, x) (L, ρ, y) := reach_resume_iff.mpr (path.trans tail.reach)
  have ho := empty_pending paired (startSound.reach hr).here.fits joint
  have either := (live_sides paired ho).mp live
  obtain ⟨a, nb⟩ := (Sys3.dead_apart_iff (F := fun _ => False)).mp joint
  have hd : (sys M sem E').Dead (L, ρ, y) := by
    unfold E'
    rw [sys_resume]
    exact a
  have matchEnd : ∃ B ξ, (sys M sem E').Reach (D, τ, x) (B, ξ, y) ∧
      (sys M sem E').Dead (B, ξ, y) ∧ (ξ.pool.dom ≠ ∅ ∨ ζ.pool.dom ≠ ∅) := by
    by_cases empty : ρ.pool.dom = ∅
    · obtain ⟨_, B, hr'⟩ := ple.base.ends _ _ ⟨empty, L, hr⟩
      exact ⟨B, ρ, hr', dead_names hw he hs (Known.reach hw hr' kn) hd,
        .inr (either.resolve_left (not_not.mpr empty))⟩
    · obtain ⟨B, ξ, hr', keep, hd'⟩ := ple.extra _ rfl y ⟨L, ρ, hr, empty, hd⟩
      exact ⟨B, ξ, hr', hd', .inl keep⟩
  obtain ⟨B, ξ, hr', hd', keep⟩ := matchEnd
  obtain ⟨⟨N, δ, q⟩, whole, paired'⟩ := (resume_merge hw hm).reach right (reach_resume_iff.mp hr')
  have e : q = q' := paired'.q_eq
  subst q
  have j : (W3r M sem E d).joined.Dead (B, ξ, y) := by
    unfold E' at hd'
    rw [sys_resume] at hd'
    exact (Sys3.dead_apart_iff (F := fun _ => False)).mpr ⟨hd', nb⟩
  have ho' := empty_pending paired' (startSound'.reach hr').here.fits j
  exact ⟨N, δ, whole, (live_sides paired' ho').mpr keep,
    merge_dead hw he hs paired' ho' (Known.reach hw whole known) (free.reach whole) j⟩

end SSA.Refinement.Context.Proofs
