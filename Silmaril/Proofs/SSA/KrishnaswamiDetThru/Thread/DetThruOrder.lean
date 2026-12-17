module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThru.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruOrder.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d.Proofs

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

open _root_.SSA.Sys

variable {St St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem Sim.sreach (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.SReach u u') :
    ∃ v', V.SReach v v' ∧ R u' v' := by
  induction h with
  | refl => exact ⟨v, Relation.ReflTransGen.refl, hR⟩
  | tail _ ht ih =>
    obtain ⟨v₁, hv₁, hR₁⟩ := ih
    obtain ⟨v₂, hv₂, hR₂⟩ := hS.step _ _ _ hR₁ ht
    exact ⟨v₂, hv₁.tail hv₂, hR₂⟩

end Sys

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section Done

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {z : X} {r : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.done_pool : (Cfg.done T t z r o : Cfg 𝔸 S W Fml X).pool.dom = ∅ :=
  one_done_pool

theorem Cfg.smul_done (π : FinPerm 𝔸) :
    π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) =
      Cfg.done (π • T) (π t) (π • z) (π • r) (π • o) := by
  unfold Cfg.done
  rw [Cfg.smul_putOut, Cfg.smul_dropThr, Cfg.smul_one, Tree.smul_ret]

theorem Start.smul_done [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {p : Part 𝔸 W Fml} {q : E.Q}
    (hK : Start E D₁ T t p o q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D₁, π a = a) (z : X)
    (r : Part 𝔸 W Fml) :
    π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = Cfg.done T t (π • z) (π • r) o ∧ π • q = q := by
  have hπ' : ∀ a ∈ (↑D₁ : Set 𝔸), π a = a := fun a ha => hπ a (Finset.mem_coe.1 ha)
  have ho : π • o = o := by
    cases o with
    | none => rfl
    | some Q => exact congrArg some (supports_iff_supp.2 (hK.tok Q rfl) π hπ')
  refine ⟨?_, hK.state π hπ'⟩
  rw [Cfg.smul_done, hK.tbl π hπ', hπ t hK.id, ho]

end Done

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_noMv {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).SReach u u') : (sys M sem E.noMv).SReach u u' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    cases hs with
    | mk hF hst hd => exact EStep.mk (part := E.noMv.part) hF hst hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem div_noMv {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Div u) :
    (sys M sem E.noMv).Div u := by
  refine Sys.div_of (U := sys M sem E) (V := sys M sem E.noMv) (R := fun u v => v = u) ?_ ?_
    rfl h
  · rintro u _ u' rfl hs
    cases hs with
    | mk hF hst hd => exact ⟨_, EStep.mk (part := E.noMv.part) hF hst hd, rfl⟩
  · rintro u _ rfl hb
    exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_step_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : ¬ (sys M sem E).step (D, σ, q) u' := by
  intro hs
  cases hs with
  | mk _ hst _ =>
    have hmem := hst.mem_pool
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_div_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅) :
    ¬ (sys M sem E).Div (D, σ, q) := by
  intro hd
  rcases hd.unfold with ⟨s, p', hs⟩ | ⟨s', hs, -⟩
  · have := FMap.mem_dom_of_eq_some hs
    rw [he] at this
    exact Finset.notMem_empty _ this
  · exact not_step_empty he s' hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem reach_noMv_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E.noMv).Reach (D, σ, q) u') :
    u' = (D, σ, q) := by
  induction h with
  | refl => rfl
  | tail _ htr ih =>
    subst ih
    rcases htr with hs | ⟨acc, hm⟩
    · exact (not_step_empty (E := E.noMv) he _ hs).elim
    · cases hm with
      | mk _ hmE _ _ _ => exact hmE.elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem exists_end_of_not_div {D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hnb : ∀ q', ¬ StuckAt M sem E.noMv D₁ σ q q') (hnd : ¬ (sys M sem E).Div (D₁, σ, q)) :
    ∃ D' σf, (sys M sem E).SReach (D₁, σ, q) (D', σf, q) ∧ σf.pool.dom = ∅ := by
  have hnd' : ¬ (sys M sem E.noMv).Div (D₁, σ, q) := fun hd => hnd (noMv_div hd)
  obtain ⟨⟨D', σ', q'⟩, hsr, hnbot, hns⟩ := rest_of_not_div hnd'
  have hq : q' = q := sreach_env hsr
  subst hq
  refine ⟨D', σ', noMv_sreach hsr.reach, ?_⟩
  by_contra hne
  refine hnb q' ⟨D', σ', hsr.reach, hne, hnbot, ?_⟩
  rintro s' (hs | ⟨acc, hm⟩)
  · exact hns s' hs
  · cases hm with
    | mk _ hmE _ _ _ => exact hmE.elim

section Le

variable [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}

theorem LeRet.sreach_end (h : LeRet M sem D c c' p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q))
    (he : σf.pool.dom = ∅) :
    ∃ D'', (sys M sem E).SReach (D₁, Cfg.one T t c' p o, q) (D'', σf, q) := by
  obtain ⟨-, D'', hr'⟩ := h.shows.ends E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF σf q
    ⟨he, D', (sreach_noMv hr).reach⟩
  exact ⟨D'', noMv_sreach hr'⟩

theorem LeRet.div_start (h : LeRet M sem D c c' p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hd : (sys M sem E).Div (D₁, Cfg.one T t c p o, q)) :
    (sys M sem E).Div (D₁, Cfg.one T t c' p o, q) := by
  obtain ⟨D', σ', hr, hd'⟩ := h.shows.divAt E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF q
    ⟨D₁, _, Sys.Reach.refl _, div_noMv hd⟩
  exact Sys.Div.of_sreach (noMv_sreach hr) (noMv_div hd')

end Le

theorem ShLe.names [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G D : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : ShLeB387 M sem E G u (D, σ, q)) (hK : Known E D σ q) (hG : G ⊆ D) (D' : Finset 𝔸) :
    ShLeB387 M sem E G u (D', σ, q) :=
  (h.trans (ShLeB387.more hW hE hsem hK hG (Finset.subset_union_left (s₂ := D')))).fewer
    Finset.subset_union_right

namespace DetThru

variable [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}

theorem done_of_end (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q)) (he : σf.pool.dom = ∅) :
    ∃ z r, σf = Cfg.done T t z r o := by
  have hr' : (sys M sem E.noMv).Reach (D₁, Cfg.one T t c p o, q) (D', σf, q) :=
    (sreach_noMv hr).reach
  obtain ⟨h1, h2⟩ := h E.noMv D₁ q t T o hD hK.noMv hF
  obtain ⟨D₂, z, r, hsr⟩ := h1 ⟨σf, q, he, D', hr'⟩
  obtain ⟨w, hrw, ⟨π, hπ, e⟩, -⟩ := (h2 D₂ z r hsr).fin (fun x => x = (σf, q)) false
    ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact he), fun e => nomatch e⟩
    ⟨(D', σf, q), hr', rfl, fun e => nomatch e⟩
  obtain rfl := reach_noMv_empty Cfg.done_pool hrw
  have e₁ : π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = σf := (Prod.mk.inj e).1
  exact ⟨π • z, π • r, by rw [← e₁, (Start.smul_done hK hπ z r).1]⟩

theorem not_div (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hend : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t c p o) q σ' q') :
    ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := by
  intro hd
  obtain ⟨D₂, z, r, hsr⟩ := (h E D₁ q t T o hD hK hF).1 hend
  obtain ⟨w, hrw, -, hdw⟩ := ((h E.noMv D₁ q t T o hD hK.noMv hF).2 D₂ z r (sreach_noMv hsr)).fin
    (fun x => x.2 = q) true ⟨fun σ₁ q₁ e => Or.inr fun _ => e, fun _ _ _ _ e => e⟩
    ⟨(D₁, Cfg.one T t c p o, q), Sys.Reach.refl _, rfl, fun _ => div_noMv hd⟩
  obtain rfl := reach_noMv_empty Cfg.done_pool hrw
  exact not_div_empty Cfg.done_pool (hdw rfl)

theorem done_unique (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D₂ D₃ : Finset 𝔸} {z z' : X}
    {r r' : Part 𝔸 W Fml}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q))
    (hr' : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₃, Cfg.done T t z' r' o, q)) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ π • z = z' ∧ π • r = r' := by
  obtain ⟨w, hrw, ⟨π, hπ, e⟩, -⟩ :=
    ((h E.noMv D₁ q t T o hD hK.noMv hF).2 D₂ z r (sreach_noMv hr)).fin
      (fun x => x = (Cfg.done T t z' r' o, q)) false
      ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact Cfg.done_pool),
        fun e => nomatch e⟩
      ⟨(D₃, Cfg.done T t z' r' o, q), (sreach_noMv hr').reach, rfl, fun e => nomatch e⟩
  obtain rfl := reach_noMv_empty Cfg.done_pool hrw
  have e₁ : π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = Cfg.done T t z' r' o :=
    (Prod.mk.inj e).1
  rw [(Start.smul_done hK hπ z r).1] at e₁
  have e₂ := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.out.val t) e₁
  have e₃ : some (π • z, π • r) = some (z', r') :=
    (one_done_out (S := S) (T := T) (t := t) (x := π • z) (p := π • r) (o := o)).symm.trans
      (e₂.trans (one_done_out (S := S) (T := T) (t := t) (x := z') (p := r') (o := o)))
  obtain ⟨e₄, e₅⟩ := Prod.mk.inj (Option.some.inj e₃)
  exact ⟨π, hπ, e₄, e₅⟩

theorem of_le (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c p) : DetThru M sem D c p := by
  intro E _ D₁ q t T o hD hK hF
  have hF' : Fits sem (Cfg.one T t c' p o) (E.part q) := fits_one_iff.1 hF
  have hKc' : Known E D₁ (Cfg.one T t c' p o) q :=
    hK.known (hle.valid'.sup.mono (Finset.coe_subset.2 hD))
  refine ⟨fun hend => ?_, fun D₂ z r hsr => ?_⟩
  · obtain ⟨σ', q', hσ'⟩ := hend
    have hend' : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t c' p o) q σ' q' :=
      ⟨σ', q', hle.shows.ends E D₁ q t T o hD hK (stopOk_empty o) hF σ' q' hσ'⟩
    have hnd : ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := fun hd =>
      not_div h hD hK hF' hend' (LeRet.div_start hle hD hK hF hd)
    obtain ⟨D', σf, hr, he⟩ := exists_end_of_not_div
      (nbR_iff.1 hnb E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF) hnd
    obtain ⟨D'', hr'⟩ := LeRet.sreach_end hle hD hK hF hr he
    obtain ⟨z, r, rfl⟩ := done_of_end h hD hK hF' hr' he
    exact ⟨D', z, r, hr⟩
  · obtain ⟨D'', hr'⟩ := LeRet.sreach_end hle hD hK hF hsr Cfg.done_pool
    have h1 : ShLeB387 M sem E D₁ (D₁, Cfg.one T t c p o, q) (D₁, Cfg.one T t c' p o, q) :=
      ShLeB387.of_poolLe (showsLeS_iff.1 hle.shows E D₁ q t T o hD hK (stopOk_empty o) hF)
    have h2 := (h E D₁ q t T o hD hK hF').2 D'' z r hr'
    exact h1.trans (ShLe.names hW hE hsem h2 (Known.reach hW hr'.reach hKc')
      (names_of_reach hr'.reach) D₂)

theorem forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (h : DetThru M sem (D ∪ s) c p) : DetThru M sem D c p := by
  intro E _ D₁ q t T o hD hK hF
  have hK' : Start E (D₁ ∪ s) T t p o q := hK.mono Finset.subset_union_left
  obtain ⟨h1, h2⟩ := h E (D₁ ∪ s) q t T o (Finset.union_subset_union_left hD) hK' hF
  have hKn : Known E D₁ (Cfg.one T t c p o) q := hK.known (hc.mono (Finset.coe_subset.2 hD))
  have hKn' : Known E (D₁ ∪ s) (Cfg.one T t c p o) q := hKn.mono Finset.subset_union_left
  have hR₀ : MoreRel E D₁ s (D₁, Cfg.one T t c p o, q) (D₁ ∪ s, Cfg.one T t c p o, q) := by
    refine ⟨Finset.Subset.refl _, hKn, 1, fun _ _ => rfl, ?_⟩
    show (D₁ ∪ s, Cfg.one T t c p o, q) =
      (D₁.map (1 : FinPerm 𝔸).toEmbedding ∪ s, (1 : FinPerm 𝔸) • Cfg.one T t c p o,
        (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
  have hS := more_sim (M := M) hW hE hsem hK.env s
  refine ⟨?_, fun D₂ z r hsr => ?_⟩
  · rintro ⟨σ', q', he, D', hr⟩
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := hS.reach hR₀ hr
    obtain ⟨D₂, z, r, hsr⟩ := h1 ⟨π • σ', π • q',
      by rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty], _, hr'⟩
    obtain ⟨⟨Dw, τ⟩, hr₃, -, hw⟩ := Sys.Sim.sreach (fewer_sim (M := M) (sem := sem) (E := E))
      (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D₁, Cfg.one T t c p o, q))
      ⟨Finset.subset_union_left, rfl⟩ hsr
    change τ = (Cfg.done T t z r o, q) at hw
    subst hw
    exact ⟨Dw, z, r, hr₃⟩
  · obtain ⟨v', hr', hD₁₂, hK₂, π, hπ, rfl⟩ := Sys.Sim.sreach hS hR₀ hsr
    have hinv : ∀ a ∈ D₁, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
    obtain ⟨e₁, e₂⟩ := Start.smul_done hK (S := S) hπ z r
    change (sys M sem E).SReach (D₁ ∪ s, Cfg.one T t c p o, q)
      (D₂.map π.toEmbedding ∪ s, π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X), π • q) at hr'
    rw [e₁, e₂] at hr'
    have h3 : ShLeB387 M sem E D₁ (D₁, Cfg.one T t c p o, q)
        (D₂.map π.toEmbedding ∪ s, Cfg.done T t (π • z) (π • r) o, q) :=
      (ShLeB387.more hW hE hsem hKn (Finset.Subset.refl D₁) Finset.subset_union_left).trans
        ((h2 _ _ _ hr').mono Finset.subset_union_left)
    have hKe := Known.reach hW hr'.reach hKn'
    have hG : D₁ ⊆ D₂.map π.toEmbedding ∪ s :=
      Finset.subset_union_left.trans (names_of_reach hr'.reach)
    have h4 := ShLeB387.rename (M := M) hW hE hsem hK.env hKe hG hinv D₂
    obtain ⟨e₃, e₄⟩ := Start.smul_done hK (S := S) hinv (π • z) (π • r)
    rw [e₃, e₄, inv_smul_smul, inv_smul_smul] at h4
    exact (h3.trans h4).fewer Finset.subset_union_right

theorem conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c' p)
    (hnd : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) (D₁ : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml)
      (q : E.Q), D ⊆ D₁ → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) :
    LeRet M sem D c' c p := by
  refine ⟨hle.valid', hle.valid, showsLeS_iff.2 fun E _ D₁ q t T o hD hK _ hF' => ?_,
    fun E _ D₁ q t T o hD hK hS hF' q' hs =>
      (nbR_iff.1 hnb E D₁ q t T o hD hK hS hF' q' hs).elim⟩
  have hF : Fits sem (Cfg.one T t c p o) (E.part q) := fits_one_iff.1 hF'
  have hKc : Known E D₁ (Cfg.one T t c p o) q :=
    hK.known (hle.valid.sup.mono (Finset.coe_subset.2 hD))
  have hKc' : Known E D₁ (Cfg.one T t c' p o) q :=
    hK.known (hle.valid'.sup.mono (Finset.coe_subset.2 hD))
  have hndc : ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := fun hd =>
    hnd E D₁ T t o q hD (LeRet.div_start hle hD hK hF hd)
  have hnbc : ∀ q', ¬ StuckAt M sem E.noMv D₁ (Cfg.one T t c p o) q q' := fun q' hs =>
    nbR_iff.1 hnb E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF' q'
      (hle.stuck E.noMv D₁ q t T o hD hK.noMv (stopOk_empty o) hF q' hs)
  obtain ⟨Dc, σf, hr, he⟩ := exists_end_of_not_div hnbc hndc
  obtain ⟨D'', hr'⟩ := LeRet.sreach_end hle hD hK hF hr he
  obtain ⟨z, r, rfl⟩ := done_of_end h hD hK hF' hr' he
  have h2 := (h E D₁ q t T o hD hK hF').2 D'' z r hr'
  exact ShLeB387.poolLe hE hsem (ShLeB387.of_reach hr.reach
    (ShLe.names hW hE hsem h2 (Known.reach hW hr'.reach hKc') (names_of_reach hr'.reach) Dc)) hKc

end DetThru

end SC.Pool

end SSA.V54a6cc9d.Proofs
