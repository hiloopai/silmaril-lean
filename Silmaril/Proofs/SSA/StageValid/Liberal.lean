module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms

/-! Faults on the two sides of Neel Krishnaswami's liberal simulation.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg
open SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_reach)
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml X : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml X}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

namespace Proofs

theorem joined_fault_iff (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant)
    (semEq : ∀ (θ : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → θ • p ∈ sem (θ • φ))
    (rel : LibJoinF M sem E G π v u m) :
    LFault M sem u.1 u.2.1 ↔ LFault M sem v.1 v.2.1 ∨ LFault M sem v.1 v.2.2.pool := by
  have j := rel.base.base
  let σ := v.2.1
  let ρ := v.2.2.pool
  have tok {a b : Cfg 𝔸 S W Fml X} (mix : Mix m.tok a.tok b.tok)
      (off : Disjoint b.tok.dom (a.pool.dom ∪ a.out.dom)) {t : 𝔸} (ht : t ∈ a.pool.dom) :
      m.tok.val t = a.tok.val t := by
    have no := FMap.val_eq_none (Finset.disjoint_right.mp off (Finset.mem_union_left _ ht))
    rcases mix t with ⟨e, _⟩ | ⟨e, e'⟩
    · exact e
    · exact (e.trans no).trans e'.symm
  have left {t : 𝔸} (ht : t ∈ σ.pool.dom) : m.tok.val t = σ.tok.val t :=
    tok j.mg.tok rel.tokApart.2 ht
  have right {t : 𝔸} (ht : t ∈ ρ.pool.dom) : m.tok.val t = ρ.tok.val t :=
    tok j.mg.tok.symm rel.tokApart.1 ht
  have split : LFault M sem v.1 m ↔ LFault M sem v.1 σ ∨ LFault M sem v.1 ρ := by
    constructor
    · rintro ⟨t, c, p, ht, hf⟩
      rcases j.mg.pool.cases ht with ⟨a, _⟩ | ⟨b, _⟩
      · exact .inl ⟨t, c, p, a, left (FMap.mem_dom_of_eq_some a) ▸ hf⟩
      · exact .inr ⟨t, c, p, b, right (FMap.mem_dom_of_eq_some b) ▸ hf⟩
    · rintro (⟨t, c, p, ht, hf⟩ | ⟨t, c, p, ht, hf⟩)
      · exact ⟨t, c, p, j.mg.pool.left ht, (left (FMap.mem_dom_of_eq_some ht)).symm ▸ hf⟩
      · exact ⟨t, c, p, j.mg.pool.right ht, (right (FMap.mem_dom_of_eq_some ht)).symm ▸ hf⟩
  have sup : ∀ t c p, m.pool.val t = some (c, p) → Supports (↑v.1 : Set 𝔸) c := by
    obtain ⟨s, sub, _, hs, hr, _⟩ := rel.base.freeX
    intro t c p ht
    rcases j.mg.pool.cases ht with ⟨a, _⟩ | ⟨b, _⟩
    · exact (Cfg.supports_thr hs a).2.1.mono (Finset.coe_subset.mpr sub)
    · exact (Cfg.supports_thr hr b).2.1.mono (Finset.coe_subset.mpr sub)
  refine Iff.trans ?_ split
  constructor
  · intro bad
    have k := bad.rename eqv w1 semEq π⁻¹ v.1 (fun _ _ _ ht => (Cfg.supports_thr j.knownT.pool ht).2.1)
    rw [j.pool, inv_smul_smul] at k
    exact k.mono Finset.subset_union_right
  · intro bad
    rw [j.pool]
    exact (bad.rename eqv w1 semEq π u.1 sup).mono Finset.subset_union_right

theorem liberal_sound (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant) (noInv : M.NoInvent)
    (pers : ∀ a, M.PersAct a) (loc : ∀ a, M.LocalAct a)
    (semEq : ∀ (θ : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → θ • p ∈ sem (θ • φ))
    (tok : TokNamed sem) (named : E.Named G) (F : E.Q → Prop)
    (rel : LibJoinF M sem E G π v u m) (sound : Sound M sem E u) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Sound M sem L v ∧ ∀ w, (sys M sem L).Reach v w → ¬ LFault M sem w.1 w.2.2.pool := by
  intro L
  have both : ∀ w, (sys M sem L).Reach v w → Ok M sem L w ∧ ¬ LFault M sem w.1 w.2.2.pool := by
    intro w path
    obtain ⟨_, _, _, hr, h⟩ := libJoinF_reach w1 eqv noInv pers loc semEq tok named F rel path
    have safe := mt (joined_fault_iff w1 eqv semEq h).mpr (sound.reach hr).here.nofault
    have j := h.base.base
    exact ⟨⟨j.fitS, fun hf => safe (.inl hf),
      fun _ _ _ ht => (Cfg.supports_thr j.knownS.pool ht).2.1⟩, fun hf => safe (.inr hf)⟩
  exact ⟨fun w h => (both w h).1, fun w h => (both w h).2⟩

end Proofs
end SSA.Pool.StageValid
