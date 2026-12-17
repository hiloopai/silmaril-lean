module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruThr.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRBind.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruAll.lean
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
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem DetR.thru (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThru M sem D c p := by
  have hM : ∀ a, M.PersAct a := fun a => (hL a).persAct
  induction h with
  | thr c₀ hD hs hd hle =>
    have hN := V4b3f8f5b.SC.Pool.DetR.nbR hW hM hE hI hsem hnb hle.valid.sup
      (V4b3f8f5b.SC.Pool.DetR.thr c₀ (Finset.Subset.refl _) hs hd hle)
    have h2 := DetThru.of_le hW hE hsem hle (Vb0560279.SC.Pool.DetThru.thrF hW hE hI hL hnb hsem hs hd) hN
    rw [← Finset.union_eq_right.2 hD] at h2
    exact DetThru.forget hW hE hsem hc h2
  | seq u κ Mid hD hκ hsd hv hdu hdk hle ihu ihk =>
    have hN := V4b3f8f5b.SC.Pool.DetR.nbR hW hM hE hI hsem hnb hle.valid.sup
      (V4b3f8f5b.SC.Pool.DetR.seq u κ Mid (Finset.Subset.refl _) hκ hsd hv hdu hdk hle)
    have h1 : DetThru M sem _ (Tree.bind u κ) _ :=
      DetThru.bind hW hM hE hI hsem hκ hsd hv (ihu hv.sup)
        (fun D' z r hDD hz hr hm => ihk D' z r hDD hz hr hm
          (hκ.apply_of (hsd.trans hDD)
            (supports_iff_supp.2 (Machine.supported_ret_subset hz))))
        hle.valid'
    have h2 := DetThru.of_le hW hE hsem hle h1 hN
    rw [← Finset.union_eq_right.2 hD] at h2
    exact DetThru.forget hW hE hsem hc h2
  | loop b J a hD hJ hb hsd hv hdb ha hm hle ih =>
    have hN := V4b3f8f5b.SC.Pool.DetR.nbR hW hM hE hI hsem hnb hle.valid.sup
      (V4b3f8f5b.SC.Pool.DetR.loop b J a (Finset.Subset.refl _) hJ hb hsd hv hdb ha hm hle)
    have h1 : DetThru M sem _ (Tree.dagger b a) _ :=
      DetThru.dagger hW hM hE hI hsem hJ hb hsd hv
        (fun D' a' r hs ha' _ hm' => ih D' a' r hs ha' hm'
          (hb.apply_of hs (supports_iff_supp.2 (Machine.supported_ret_subset ha'))))
        ha hm hle.valid'
    have h2 := DetThru.of_le hW hE hsem hle h1 hN
    rw [← Finset.union_eq_right.2 hD] at h2
    exact DetThru.forget hW hE hsem hc h2

theorem DetR.done_of_end (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q)) (he : σf.pool.dom = ∅) :
    ∃ z r, σf = Cfg.done T t z r o :=
  (DetR.thru hW hE hI hL hnb hsem hc h).done_of_end hD hK hF hr he

theorem DetR.done_unique (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D₂ D₃ : Finset 𝔸} {z z' : X}
    {r r' : Part 𝔸 W Fml}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q))
    (hr' : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₃, Cfg.done T t z' r' o, q)) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ π • z = z' ∧ π • r = r' :=
  (DetR.thru hW hE hI hL hnb hsem hc h).done_unique hD hK hF hr hr'

theorem detConv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)) :
    V4b3f8f5b.SC.Pool.DetConv M sem := by
  intro X _ D c c' p _ hle hdet hnd
  exact DetThru.conv hW hE hsem hle (DetR.thru hW hE hI hL hnb hsem hle.valid'.sup hdet)
    (V4b3f8f5b.SC.Pool.DetR.nbR hW (fun a => (hL a).persAct) hE hI hsem hnb hle.valid'.sup hdet) hnd

end SC.Pool

namespace Machine.Sched

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open SSA.V54a6cc9d.Machine.Sched
open SSA.Vb0560279.Proofs.SC.Pool
open SSA.Vb0560279.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} (𝒮 : M.Sched)

theorem not_detR (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {p : Part 𝔸 W Fml} (hs : HasStart S (S.R 𝒮.ch) sem D p) :
    ¬ V4b3f8f5b.SC.Pool.DetR M sem D (Tree.thrF (Tree.op 𝒮.ch)) p := fun h =>
  V54a6cc9d.Machine.Sched.not_detThru 𝒮 hW hE hI hsem hnb hs
    (DetR.thru hW hE hI hL hnb hsem (Tree.thrF_supports fun π _ => 𝒮.smul_op π) h)

theorem validRuns_flip (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) p :=
  validRuns_of_safeD ((𝒮.safeD_flip (fun _ => ∅) D p).conseq (fun _ _ _ => trivial)
    fun _ => subset_rfl)

end Machine.Sched

end SSA.Vb0560279.Proofs
