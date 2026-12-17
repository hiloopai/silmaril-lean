module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawJoinR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolRoCutR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawRuns.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem LeR.of_pools (hW : NomSepAlg.W1 𝔸 W) {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
      Sound M sem E (D₁, Cfg.one T t c p o, q) → Sound M sem E (D₁, Cfg.one T t c' p o, q) →
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q) : LeR M sem Sp D c c' p :=
  have key : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
    fun E _ D₁ q t T o hD hSt hSo hF =>
      h E D₁ q t T o hD hSt hF (hSt.known (hv.sup.mono (Finset.coe_subset.2 hD)))
        (hSt.known (hv'.sup.mono (Finset.coe_subset.2 hD)))
        (hv.valid hW hD hSt hSo hF).sound (hv'.valid hW hD hSt hSo (fits_one_iff.1 hF)).sound
  ⟨hv, hv', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSo hF => (key E D₁ q t T o hD hSt hSo hF).le,
    fun E _ D₁ q t T o hD hSt hSo hF => (key E D₁ q t T o hD hSt hSo hF).stuck⟩

theorem LeR.join_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  LeR.of_pools hW hv hv' fun E _ D₁ q t T o _ hSt _ hK hK' hG hG' => by
    obtain ⟨Qa, pa, hja⟩ := not_thrFault_join (hG.thread (FMap.val_single_self _ _)).1
    obtain ⟨Qb, pb, hjb⟩ := not_thrFault_join (hG'.thread (FMap.val_single_self _ _)).1
    exact PoolLeR.of_isim hW (jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu hGv hKu hKv hne hd => h.dead hW hE hsem hGu hGv hKu hKv hne hd)
      (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hja))) hK hK' hG hG'

theorem EquivR.newlock_destroy_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  refine ⟨LeR.of_pools hW hv hv' fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_pools hW hv' hv fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact PoolLeR.of_isim hW nd_isim (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (NDRel.start (E := E) (t := t) (R := R) (r := r) (p := p) (T := T) (tk := tokOne t o)
        (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)) hK hK' hG hG'
  · obtain ⟨D₂, hD₂, hr⟩ := nd_sreach_of (D := D₁)
      (not_thrFault_newlock (hG'.thread (FMap.val_single_self _ _)).1) (fits_one_iff.1 hF)
    exact PoolLeR.of_sreach hW hE hsem hK hK' hD₂ hr

theorem EquivR.acquire_release_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p := by
  refine ⟨LeR.of_pools hW hv hv' fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_pools hW hv' hv fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact PoolLeR.of_isim hW ar_isim (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hfull hGu hKv hne hd)
      (ARRel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hG hG'
  · obtain ⟨D₂, hD₂, hr⟩ := ar_sreach (D := D₁) hfull (fits_one_iff.1 hF)
    exact PoolLeR.of_sreach hW hE hsem hK hK' hD₂ hr

theorem Sound.detach_one {E : SSA.Pool.Env 𝔸 W Fml X} {t a : 𝔸} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {c₀ : Tree (thrSigF 𝔸 Fml S).R X} (hr : ∀ x, c₀ ≠ Tree.ret x)
    (hs : ∀ κ, c₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hG : Sound M sem E (D, (⟨T, FMap.single t (detachN a c₀, p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X), q)) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml) (D' : Finset 𝔸), Join p₀ (hdl W a Q) p ∧
      (∀ x ∈ sem Q, x = emp) ∧
      M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) Sp D' c₀ p₀ := by
  obtain ⟨z, hF⟩ := hG.here.fits
  have ht : (⟨T, FMap.single t (detachN a c₀, p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X).pool.val t = some (detachN a c₀, p) := FMap.val_single_self _ _
  obtain ⟨Q, p₀, hj, hQ⟩ := not_thrFault_detach (hG.thread ht).1
  obtain ⟨e, -, -, hact1⟩ := hF.detach ht hj hQ
  have hstep1 := Step.detach (M := M) (g := E.part q) ht hact1
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_empty_left _)
  rw [one_setThr] at e1
  have hG₁ := hG.step e1
  obtain ⟨z₁, hF₁⟩ := hG₁.here.fits
  have ht₁ : (⟨T.thDel a, FMap.single t (c₀, p₀), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X).pool.val t = some (c₀, p₀) := FMap.val_single_self _ _
  exact ⟨Q, p₀, _, hj, hQ, safeDF_of_not_thrFault hF₁ ht₁ (hG₁.thread ht₁).1 (hG₁.thread ht₁).2
    (fun x e => absurd e (hr x)) (fun κ e => absurd e (hs κ))⟩

theorem EquivR.detach_past_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a : 𝔸} {k : ThrKind} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  refine ⟨LeR.of_pools hW hv hv' fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_pools hW hv' hv fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · obtain ⟨Q, p₀, hj, -⟩ := not_thrFault_detach (hG.thread (FMap.val_single_self _ _)).1
    exact PoolLeR.of_isim hW (da_isim hSt.env.fresh (da_mid hk hk')) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · obtain ⟨Q, p₀, D', hj, hQ, hs₀⟩ := Sound.detach_one (Sp := Sp)
      (fun x e => Tree.ret_ne_node x _ _ e.symm) (fun κ₁ e => hk' (by cases Tree.node_act_inj e; rfl)) hG'
    exact PoolLeR.of_isim hW (db_isim hk hk' hj hQ hs₀) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu hGv hKu hKv hne hd => h.dead hW hE hsem hGu hGv hKu hKv hne hd)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hG hG'

theorem EquivR.detach_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a : 𝔸} {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  refine ⟨LeR.of_pools hW hv hv' fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_pools hW hv' hv fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · obtain ⟨Q, p₀, hj, -⟩ := not_thrFault_detach (hG.thread (FMap.val_single_self _ _)).1
    exact PoolLeR.of_isim hW (da_isim hSt.env.fresh daf_mid) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
        (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · obtain ⟨Q, p₀, D', hj, hQ, hs₀⟩ := Sound.detach_one (Sp := Sp)
      (fun x e => Tree.ret_ne_node x _ _ e.symm) (fun κ₁ e => by cases Tree.node_act_inj e) hG'
    exact PoolLeR.of_isim hW (dfb_isim hj hQ hs₀) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DFRelD16.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'

theorem EquivRet.of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF c' : Tree (thrSigF 𝔸 Fml S).R X) p)
    (hag : M.AgreeNom D c c' p.1) :
    EquivRet M sem D (Tree.thrF c) (Tree.thrF c') p := by
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
    fun π _ x => Tree.smul_ret π _
  have hcut : M.AgreeNom D (Tree.cut (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X))
      (Tree.cut (Tree.thrF c')) p.1 := by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    exact AgreeNom.bind hE hI hW hc hc' hp1 hd hd hag fun x h' _ => AgreeNom.refl _ _ _
  exact EquivR.of_cut hW hE hI hsem hnb hv hv' hcut

end LawRuns.SC.Pool.Proofs

end SSA
