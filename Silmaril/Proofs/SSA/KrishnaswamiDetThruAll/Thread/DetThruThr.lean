module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruThr.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open SSA.Vb0560279.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section Done

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_dom : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X).pool.dom = ∅ :=
  one_done_pool

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_out : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X).out.val t = some (x, p) :=
  one_done_out

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_ne_one {T' : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p' : Part 𝔸 W Fml} : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X) ≠ Cfg.one T' t c p' o := fun e =>
  one_dom_ne (T := T') (t := t) (c := c) (p := p') (o := o) (by rw [← e]; exact done_dom)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem step_done (g : Part 𝔸 W Fml) :
    Step M sem (Cfg.one T t (Tree.ret x) p o) g t ∅ ∅ (Cfg.done T t x p o) :=
  Step.ret (FMap.val_single_self _ _)

end Done

theorem DetThru.thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hs : Supports (↑D : Set 𝔸) c₀) (hd : M.Det c₀ {p.1}) :
    DetThru M sem D (Tree.thrF c₀) p := by
  intro E _ D₁ q t T o hD hK hF
  have hc₀ : Supports (↑D₁ : Set 𝔸) c₀ := hs.mono (Finset.coe_subset.2 hD)
  obtain ⟨hnf, hone⟩ := hd p.1 rfl emp p.1 (join_emp _)

  have hnd : ∀ B x h, M.Exits c₀ p.1 B x h → ¬ M.Diverges c₀ p.1 := by
    intro B x h hx
    rcases hone with ⟨-, hno⟩ | ⟨-, -, hnd, -⟩
    · exact (hno _ ⟨B, x, h, hx, rfl⟩).elim
    · exact hnd
  have hK₀ : Known E D₁ (Cfg.one T t (Tree.thrF c₀) p o) q :=
    hK.known (Tree.thrF_supports hc₀)
  refine ⟨?_, ?_⟩
  · rintro ⟨σ', q', hemp, D', hr⟩
    rcases reach_thrF hW hL hK hc₀ hnf hr with ⟨T', c, h, e, -⟩ | ⟨B, x, h, hx⟩
    · have e' : σ' = Cfg.one T' t (Tree.thrF c) (h, p.2) o := e
      rw [e'] at hemp
      exact (one_dom_ne hemp).elim
    · have hRF := runsFirst_thrF hW hE hI hL hnb hsem hK hc₀ hF hnf (hnd B x h hx)
      obtain ⟨D₂, y, p', hrun, -⟩ := hRF.1 (fun _ => True) false
        (fun _ _ _ => Or.inr fun _ => trivial) (fun _ _ _ _ _ => trivial)
        ⟨_, Sys.Reach.refl _, trivial, fun e => nomatch e⟩
      rw [Cfg.one_setThr'] at hrun
      have hsr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q)
          (D₂, Cfg.one T t (Tree.ret y) p' o, q) :=
        Sys.rtg_mono (fun _ _ h => SStep.step h) hrun.srun
      obtain ⟨z, hz⟩ : Fits sem (Cfg.one T t (Tree.ret y) p' o) (E.part q) :=
        (GoodRev.reach hsr.reach (good_thrF hW hL hnb hc₀ hF hnf (hnd B x h hx)).2).fits
      exact ⟨D₂ ∪ ∅ ∪ supp z.1, y, p',
        hsr.tail (EStep.mk hz (step_done _) (Finset.disjoint_empty_left _))⟩
  ·
    intro D₂ z r hsr
    rcases sreach_thrF hW hL hK hc₀ hnf hsr with ⟨c, h, e, -⟩ | ⟨x, h, e, B₂, hx₂, hB₂⟩
    · exact (done_ne_one (congrArg Prod.fst e)).elim
    have e₁ : (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = Cfg.done T t x (h, p.2) o :=
      congrArg Prod.fst e
    have e₂ : (z, r) = (x, ((h, p.2) : Part 𝔸 W Fml)) :=
      Option.some.inj (by rw [← done_out (T := T) (t := t) (o := o), e₁, done_out])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
    have hRF := runsFirst_thrF hW hE hI hL hnb hsem hK hc₀ hF hnf (hnd B₂ z h hx₂)
    refine ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl _) fun D' y p' hrun => ?_
    rw [Cfg.one_setThr'] at hrun ⊢
    have hsr' : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q)
        (D', Cfg.one T t (Tree.ret y) p' o, q) :=
      Sys.rtg_mono (fun _ _ h => SStep.step h) hrun.srun
    have hK' : Known E D' (Cfg.one T t (Tree.ret y) p' o) q := Known.reach hW hsr'.reach hK₀
    have hD' : D₁ ⊆ D' := names_of_reach hsr'.reach
    rcases sreach_thrF hW hL hK hc₀ hnf hsr' with ⟨c, h₁, e, ha⟩ | ⟨x, h₁, e, -⟩
    swap
    · exact (done_ne_one (congrArg Prod.fst e).symm).elim
    have e₃ := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.pool.val t) (congrArg Prod.fst e)
    simp only [Cfg.one, FMap.val_single_self, Option.some.injEq, Prod.mk.injEq] at e₃
    obtain ⟨ec, rfl⟩ := e₃
    obtain rfl : c = Tree.ret y :=
      Tree.thrF_injective (𝔸 := 𝔸) (Fml := Fml) (by rw [Tree.thrF_ret]; exact ec.symm)
    obtain ⟨B₁, hx₁, hB₁⟩ := ha.exit

    have hres : Res.mk B₁ (y, h₁) = Res.mk B₂ (z, h) := by
      rcases hone with ⟨-, hno⟩ | ⟨o₁, -, -, huniq⟩
      · exact (hno _ ⟨B₁, y, h₁, hx₁, rfl⟩).elim
      · rw [huniq _ ⟨B₁, y, h₁, hx₁, rfl⟩, huniq _ ⟨B₂, z, h, hx₂, rfl⟩]
    obtain ⟨π, hπe, hπ, -, -⟩ := Res.exists_perm_of_mk_eq hres D₁ hB₁ hB₂
    have hπe' : (π • y, π • h₁) = (z, h) := hπe
    obtain ⟨hπy, hπh⟩ := Prod.mk.inj hπe'

    have hπT : π • T = T := hK.tbl π fun a ha => hπ a (Finset.mem_coe.1 ha)
    have hπt : π t = t := hπ t hK.id
    have hπp : π • p = p := smul_eq_of_fixes_supp fun a ha => hπ a (hK.part ha)
    have hπq : π • q = q := hK.state π fun a ha => hπ a (Finset.mem_coe.1 ha)
    have hπo : π • o = o := by
      cases o with
      | none => rfl
      | some Q => exact congrArg some (smul_eq_of_fixes_supp fun a ha => hπ a (hK.tok Q rfl ha))
    have hπp2 : π • p.2 = p.2 := congrArg Prod.snd hπp
    have hdone : π • (Cfg.done T t y (h₁, p.2) o : Cfg 𝔸 S W Fml X) = Cfg.done T t z (h, p.2) o := by
      rw [Cfg.smul_done, hπT, hπt, hπo, hπy]
      show Cfg.done T t z (π • h₁, π • p.2) o = _
      rw [hπh, hπp2]

    have hKd : Known E D' (Cfg.done T t y (h₁, p.2) o : Cfg 𝔸 S W Fml X) q := by
      have hst : Step M sem (Cfg.one T t (Tree.ret y) (h₁, p.2) o) (E.part q) t ∅ ∅
          (Cfg.done T t y (h₁, p.2) o) := step_done _
      have hsup := hst.supports hW hK'.pool
      rw [Finset.union_empty] at hsup
      exact ⟨hK'.env, hsup, hK'.state⟩
    have h2 := ShLeB387.rename (M := M) hW hE hsem hK.env hKd hD' hπ D₂
    rw [hdone, hπq] at h2
    exact (ShLe.ret_done _ _ _ _ _ _ _ _).trans (h2.fewer Finset.subset_union_right)

end SC.Pool

end SSA.Vb0560279.Proofs
