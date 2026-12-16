module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Norm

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

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y]
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem live_sides (b : BRel sem E d v u) (out : v.2.1.out.dom = ∅) :
    u.2.1.pool.dom ≠ ∅ ↔ v.2.1.pool.dom ≠ ∅ ∨ v.2.2.1.pool.dom ≠ ∅ := by
  obtain ⟨K, σ, σ₂, g, q⟩ := v
  obtain ⟨τ, ρ, undo, pr, pair, _⟩ := b
  have eq := (show Unret ∅ σ τ from out ▸ undo).eq_of_empty
  subst τ
  cases pair with
  | mk split _ _ _ _ =>
    rw [← pr.pool.dom_eq]
    constructor
    · intro live
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr live
      obtain ⟨_, h⟩ := FMap.mem_dom_iff.mp hi
      rcases split.pool.cases h with ⟨l, _⟩ | ⟨r, _⟩
      · exact .inl (Finset.nonempty_iff_ne_empty.mp ⟨i, FMap.mem_dom_of_eq_some l⟩)
      · exact .inr (Finset.nonempty_iff_ne_empty.mp ⟨i, FMap.mem_dom_of_eq_some r⟩)
    · rintro (left | right) empty
      · exact left (Finset.subset_empty.mp (empty ▸ split.pool_sub_left))
      · exact right (Finset.subset_empty.mp (empty ▸ split.pool_sub_right))

theorem split_dead (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a)
    (r : FRelOf sem E (Sound M sem E) d u v) (hd : (sys M sem E).Dead u) :
    ∃ v', (W3r M sem E d).joined.SReach v v' ∧ BRel sem E d v' (v.1, u.2) ∧
      (W3r M sem E d).joined.Dead v' := by
  obtain ⟨ρ, pr, pair, sub, _, _, ids⟩ := r
  have empty : v.2.1.out.dom = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨_, out⟩ := FMap.mem_dom_iff.mp hi
    obtain ⟨_, _, bad, _⟩ := pr.out.left out
    exact bad
  have b : BRel sem E d v (v.1, u.2) := ⟨_, ρ, empty.symm ▸ Unret.refl _, pr, pair, ids⟩
  have dead : (sys M sem E).Dead (v.1, u.2) := (fewer_sim (M := M) (sem := sem) (E := E)).dead
    (u := (v.1, u.2)) (v := u) ⟨sub, rfl⟩ hd
  exact normalize_dead (resume_merge hw hm) b dead

variable [MulAction (FinPerm 𝔸) E.Q]

theorem merge_dead (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (b : BRel sem E d v u) (out : v.2.1.out.dom = ∅)
    (kn : Known E u.1 u.2.1 u.2.2) (nf : NoFault.Free M sem E u)
    (hd : (W3r M sem E d).joined.Dead v) : (sys M sem E).Dead u := by
  obtain ⟨K, σ, σ₂, g, q⟩ := v
  obtain ⟨τ, ρ, undo, pr, pair, ids⟩ := b
  have eq := (show Unret ∅ σ τ from out ▸ undo).eq_of_empty
  subst τ
  cases pair with
  | @mk D _ σ' _ _ _ _ split side fit sub ids' =>
    have sound : Sound M sem E (K, σ', q) :=
      Sound.of_known hw (kn.mono sub) fit (NoFault.free_iff_no_lFault.mp (nf.more sub))
    have r : FRelOf sem E (Sound M sem E) d (K, σ', q) (K, σ, σ₂, g, q) :=
      ⟨ρ, pr, .mk split side fit (Finset.Subset.refl _) ids',
        Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, sound, ids⟩
    exact dead_names hw he hs kn (reflect_dead (resume_split_sound hw) r hd)

end SSA.Refinement.Context.Proofs
