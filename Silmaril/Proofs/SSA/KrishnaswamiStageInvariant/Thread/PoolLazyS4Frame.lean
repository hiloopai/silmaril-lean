module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Frame.lean
   Revision cf4d43945702a529c117269f94400e52b738a116. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vcf4d4394.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (IsTake TakeChain)

private theorem s4f_frame_part
  {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g g' f gf z : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (h : TAct sem σ.toTbl g l T' g')
    (hl : IsTake (X := X) (.node l)) (hj : Join g f gf) (hF : FitsAt sem σ gf z) :
    ∃ gf', Join g' f gf' := by
  obtain ⟨E, hE, hgE⟩ := hF.prod.take Cfg.env_mem_slots
  have hgE' : Join gf E z := hgE
  cases h with
  | fork _ _ _ _ => exact hl.elim
  | stop _ _ _ _ _ _ => exact hl.elim
  | detach _ _ _ _ _ _ _ => exact hl.elim
  | newlock _ _ _ _ _ _ _ _ => exact hl.elim
  | release _ _ _ _ _ _ _ _ _ => exact hl.elim
  | join a Q pq hj₀ ha hj' =>
    obtain ⟨e, -, hje⟩ := hE.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)⟩)
    rw [Cfg.part_ent_of ha] at hje
    obtain ⟨gfr, hgfr, -⟩ := join_assoc' hgE' hje
    obtain ⟨fr, hfr, hgfr'⟩ := join_assoc hj hgfr
    obtain ⟨y, hy, -⟩ := join_xchg hj₀ hgfr'
    obtain ⟨pr, hpr, hprf⟩ := join_assoc' hy (join_comm hfr)
    obtain rfl := join_func hj' hpr
    exact ⟨y, hprf⟩
  | destroy ℓ R r hj₀ hl₀ hj' =>
    obtain ⟨e, -, hje⟩ := hE.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl₀)⟩)
    rw [Cfg.part_lock_of hl₀] at hje
    obtain ⟨gfr, hgfr, -⟩ := join_assoc' hgE' hje
    obtain ⟨fr, hfr, hgfr'⟩ := join_assoc hj hgfr
    obtain ⟨y, hy, -⟩ := join_xchg hj₀ hgfr'
    obtain ⟨pr, hpr, hprf⟩ := join_assoc' hy (join_comm hfr)
    obtain rfl := join_func hj' hpr
    exact ⟨y, hprf⟩
  | acquire ℓ cl r hh hj₀ hl₀ hj₁ hj' =>
    obtain ⟨e, -, hje⟩ := hE.take
      (Finset.mem_erase.2 ⟨by simp, Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl₀)⟩)
    rw [Cfg.part_lock_of hl₀] at hje
    have hz : z.2.2.1.val ℓ = some (LCell.full false cl.fml) := by
      rw [hF.agree.cells, hl₀]; rfl
    obtain ⟨fE, hfE, hgz⟩ := join_assoc hj hgE'
    obtain ⟨w, hw, hwc⟩ := join_xchg hj₀ hgz
    have hwc' := cell_flip hwc hz (Or.inr rfl) true
    obtain ⟨a, ha, haz⟩ := join_xchg hw hwc'
    obtain rfl := join_func hj₁ ha
    obtain ⟨fr, hfr, hfre⟩ := join_assoc' hfE hje
    obtain ⟨b, hb, -⟩ := join_assoc' haz hfre
    obtain ⟨c, hc, hcf⟩ := join_assoc' hb (join_comm hfr)
    obtain rfl := join_func hj' hc
    exact ⟨b, hcf⟩

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem Move.proof_take_frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l ∨ ∃ (s : 𝔸) (x : X) (r : Part 𝔸 W Fml) (o : Option Fml), l = .cont s x r o)
    (hm : Move sem σ g l σ' g') (hj : Join g f gf) (hfit : Fits sem σ gf) :
    ∃ gf' : Part 𝔸 W Fml, Join g' f gf' ∧ Move sem σ gf l σ' gf' ∧ Fits sem σ' gf' := by
  obtain ⟨z, hF⟩ := hfit
  rcases hl with hl | ⟨s, x, r, o, rfl⟩
  · cases hm with
    | quiet _ => exact hl.elim
    | cont _ _ _ => exact hl.elim
    | node hact hnew =>
      rename_i lb T'
      have hpl : lb.plain := by
        cases lb <;> first | exact hl.elim | trivial
      have ht := hact.tact_of_plain hpl
      obtain ⟨gf', hj'⟩ := s4f_frame_part ht hl hj hF
      have ht' := ht.frame hj hj'
      obtain ⟨z', hz'⟩ := ht'.fitsAt_env hpl hF
      exact ⟨gf', hj', .node (.node hpl ht') hnew, z', hz'⟩
  · cases hm with
    | cont ho hp hg =>
      obtain ⟨p'', gf', hp'', hgf'⟩ := Cfg.cont_exists hF.prod ho
      obtain rfl := join_func hp hp''
      obtain ⟨y, hy, hyf⟩ := join_xchg hj hgf'
      obtain rfl := join_func hg hy
      refine ⟨gf', hyf, .cont ho hp hgf', z, Cfg.bigJoin_cont hF.prod ho hp hgf', hF.agree,
        hF.good, hF.out.mono_right ?_⟩
      show (σ.out.erase _).dom ⊆ σ.out.dom
      rw [FMap.dom_erase]
      exact Finset.erase_subset _ _

theorem RawChain.proof_frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') (hj : Join g f gf) (hfit : Fits sem σ gf) (PL PT : Finset 𝔸) :
    ∃ (gf' : Part 𝔸 W Fml) (PL' PT' : Finset 𝔸), Join g' f gf' ∧
      TakeChain sem σ gf PL PT σ' gf' PL' PT' ∧ Fits sem σ' gf' := by
  classical
  induction h generalizing gf PL PT with
  | nil => exact ⟨gf, PL, PT, hj, .nil, hfit⟩
  | @cons σ₀ σ₁ σ₂ g₀ g₁ g₂ l hl hm _ ih =>
    obtain ⟨gf₁, hj₁, hm', hfit₁⟩ := Move.proof_take_frame (Or.inl hl) hm hj hfit
    obtain ⟨gf', PL', PT', hj', htc, hfit'⟩ :=
      ih hj₁ hfit₁ (PL.filter fun ℓ => σ₁.lk.val ℓ = σ₀.lk.val ℓ)
        (PT.filter fun a => σ₁.th.val a = σ₀.th.val a)
    exact ⟨gf', PL', PT', hj', .cons hl hm' hfit₁ (fun ℓ => Finset.mem_filter)
      (fun a => Finset.mem_filter) htc, hfit'⟩

end

end SSA.Vcf4d4394.SC.Pool
