module

public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms

/-! Silmaril applies Neel Krishnaswami's nonblocking bind at 94785256
to the component typings. The intermediate assertion and exit tag
must hold at the very same result and part. -/

public section
namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

namespace SequencingProofs

private theorem bind_unit {δ : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A}
    {q : LPart A W T.Fml} {c : T.Tr (I.lab k)}
    (hd : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hv : Pool.ValidRuns I.Mt T.sem (fun _ => postD N γ q.2) (fun _ => ∅) D c q.1)
    (hc : ∀ τ, δ.has τ → Designated.SC.EffAtR τ N D c q) (ht : CEffLabR L t N)
    (det : δ.det → δ.ro) (ne : π ≠ .ro) (tag : δ.has π) :
    Pool.UnitR I.Mt T.sem π D (c.bind (t.den γ)) q.1 := by
  cases π with
  | ro => exact (ne rfl).elim
  | det =>
    have read := Designated.SC.EffAtR.bind he hi hw hl (t.funSupports_den γ) hd hq
      (hc .ro (det tag)) hv (fun x h => ht .ro γ x h) (fun h => (h rfl).elim)
    exact Pool.RoR.detR read.2
  | nb =>
    have e := hc .nb tag
    have mid := Pool.ValidRuns.names hw (hv.inter e.1)
    have next (K) x p (hk : D ⊆ K)
        (hs : Supports (↑K : Set A) (Tree.ret x : T.Tr (I.lab k)))
        (hm : ((x, p) ∈ postD N γ q.2 ∧ (N.fx x).nb) ∧ supp p ⊆ K) :
        Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) K (t.den γ x) p ∧
          Pool.NbR I.Mt T.sem (fun _ => ∅) K (t.den γ x) p := by
      obtain ⟨⟨⟨O, ho⟩, nb⟩, names⟩ := hm
      have h := ht .nb γ x nb (p, q.2.set O) ho K
        (Finset.union_subset (hd.trans hk) (Machine.supported_ret_subset hs)) names
      exact ⟨h.1.univ, h.2⟩
    have pers := Model.mt_persAct hl hw
    have eqv := Model.mt_equivariant he
    have inv := Model.mt_noInvent hi hw
    have v := Pool.ValidRuns.bind hw pers eqv inv T.sem_smul (t.funSupports_den γ) hd mid
      (fun K x p hk hs hm => (next K x p hk hs hm).1)
    exact Pool.NbR.bind hw pers eqv inv T.sem_smul (t.funSupports_den γ) hd mid e.2
      (fun K x p hk hs hm => (next K x p hk hs hm).2) v

theorem reg {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    (ht : Lab .part L t N) (hr : Reg .part N r P δ) (det : δ.det → δ.ro) :
    Reg .part L (.slet t r) P δ := by
  refine ⟨Designated.Ref.SafeRel.ValidReg.slet (scRuns_seq he hw hi hl) ht.1 hr.1, ?_⟩
  have lab := CEffLab.author_iff.mp ht.2
  have reg := CEffReg.author_iff.mp hr.2
  apply CEffReg.author_iff.mpr
  refine CEffRegR.slet he hi hw hl lab reg hr.1 ?_
  intro π ne tag γ q mem D hd hq
  exact bind_unit he hi hw hl hd hq (hr.1 γ q mem D hd hq)
    (fun τ h => reg τ h γ q mem D hd hq) lab det ne tag

theorem lab {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    (ht : Lab .part L t N) (hs : Lab .part N s K) (det : ∀ e, (K.fx e).det → (K.fx e).ro) :
    Lab .part L (.slet t s) K := by
  refine ⟨Designated.Ref.SafeRel.ValidLab.slet (scRuns_seq he hw hi hl) ht.1 hs.1, ?_⟩
  have left := CEffLab.author_iff.mp ht.2
  have right := CEffLab.author_iff.mp hs.2
  apply CEffLab.author_iff.mpr
  refine CEffLabR.slet he hi hw hl left right hs.1 ?_
  intro π ne γ e tag q mem D hd hq
  exact bind_unit he hi hw hl (Finset.subset_union_left.trans hd) hq (hs.1 γ e q mem D hd hq)
    (fun τ h => right τ γ e h q mem D hd hq) left (det e) ne tag

end SequencingProofs
end SSA.RunEffects.Reserved
