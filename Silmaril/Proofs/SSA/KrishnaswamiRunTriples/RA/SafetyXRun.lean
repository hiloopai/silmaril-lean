module

public import Silmaril.SSA.KrishnaswamiRunTriples.RA.SafetyXRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyXRun.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]

section Interp

variable {I : Interpretation 𝔸 𝒟 W} {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩}

variable {Er : RAV.Erasure 𝔸 W Mem} {MR₀ : Machine 𝔸 (I.sig.withView 𝔸) Mem₀}
  {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem} {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

theorem proof_xPart_run [Nonempty T.Fml] (MB : RAV.Beside MR₀ MR) (Wx : RAV.WExt MB E)
    (hE : MR₀.Equivariant) (hvg : RAV.ViewGrows MR₀) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hr : (xPart Er MR T E).ValidReg (.arr A Q φ) r P) {V : RA.View 𝔸} {p g z : Mem}
    (hp : (((Er.erase p, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hcur : Er.Cur V p) (hj : Join p g z) (hinv : Wx.Inv emp z) :
    ¬ RAV.RPoolFaults MR₀
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) (MB.mem z) ∧
      ∀ (B : Finset 𝔸) (x : I.ty A) (V' : RA.View 𝔸) (m' : Mem₀),
        RAV.RPoolExitsV MR₀
          (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) (MB.mem z)
          B x V' m' →
        ∀ F : Finset 𝔸, ∃ (B₁ : Finset 𝔸) (x₁ : I.ty A) (V₁ : RA.View 𝔸) (m₁ : Mem₀)
          (pm : Part 𝔸 Mem T.Fml) (p' z₁ : Mem),
          Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ MB.mem z₁ = m₁ ∧
            Join p' g z₁ ∧ Sub pm.1 p' ∧ V ≤ V₁ ∧
            (x₁, Er.eraseP pm) ∈ exitQ Q (Obs.obs ⊤ ∅) ∧ Er.Cur V₁ pm.1 := by
  -- the wholes, as parts with no token
  have hjP : Join ((p, emp) : Part 𝔸 Mem T.Fml) (g, emp) (z, emp) := ⟨hj, join_emp emp⟩
  have hsz : ∀ a : Mem, supp (𝔸 := 𝔸) ((a, emp) : Part 𝔸 Mem T.Fml) = supp a := fun a => by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hpz : supp (𝔸 := 𝔸) p ⊆ supp z := by
    rw [Er.w1 p g z hj]
    exact Finset.subset_union_left
  -- the program is safe with its part, knowing the names of the whole, of the view and of `F`
  have hsafe : ∀ F : Finset 𝔸, RAV.RSafeX MR (Er.semUp T.sem) E
      (Er.upQ fun _ => exitQ Q (Obs.obs ⊤ ∅)) (Er.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml)))
      (supp z ∪ supp V ∪ F) V (r.den (PUnit.unit : I.env [])) ((p, emp) : Part 𝔸 Mem T.Fml) :=
    fun F => hr PUnit.unit (V, ((p, emp), Obs.obs ⊤ ∅)) hp (supp z ∪ supp V ∪ F)
      ((supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _))
      ⟨hcur, Finset.subset_union_right.trans Finset.subset_union_left, by
        rw [hsz]
        exact (hpz.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
  have hzD : ∀ F : Finset 𝔸, supp (𝔸 := 𝔸) ((z, emp) : Part 𝔸 Mem T.Fml) ⊆ supp z ∪ supp V ∪ F :=
    fun F => by
      rw [hsz]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨F₀⟩ := ‹Nonempty T.Fml›
  have hgood : ∀ F : Finset 𝔸, RAV.Good MB (Er.semUp T.sem) Wx
      (Er.upQ fun _ => exitQ Q (Obs.obs ⊤ ∅)) (Er.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml)))
      ((g, emp) : Part 𝔸 Mem T.Fml) (supp z ∪ supp V ∪ F)
      (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (RAV.Views.init V) (MB.mem z)
      ⟨fun _ => r.den (PUnit.unit : I.env []), fun _ => (p, emp), fun _ => F₀, fun _ => F₀,
        fun _ => emp, emp⟩ (z, emp) :=
    fun F => RAV.Good.init (MB := MB) (W := Wx) (fun _ => F₀) (fun _ => F₀) (hsafe F) hinv
      (join_comm (join_emp _)) hjP rfl rfl (hzD F)
  refine ⟨RAV.Good.not_faults hE Er.w1 (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (hgood ∅), fun B x V' m' hex F => ?_⟩
  obtain ⟨B₁, x₁, V₁, m₁, D₁, p₁, r', pr, z₁, heq, hB, -, hV, hq, h1, h2, hm⟩ :=
    RAV.Good.exits_frame hE Er.w1 hvg (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (hgood F) hex
  exact ⟨B₁, x₁, V₁, m₁, p₁, pr.1, z₁.1, heq, hB.mono_right Finset.subset_union_right, hm,
    h2.1, ⟨r'.1, join_comm h1.1⟩, hV, hq.1, hq.2⟩

end Interp

section Step1

variable {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

theorem proof_raPart_run_triple [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}
    (hr : (raPart R T).ValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) := by
  rintro V p g m ⟨hh, hcur⟩ hj
  rw [raPart_eq_xPart] at hr
  obtain ⟨hnf, hex⟩ := proof_xPart_run (RAV.Beside.refl R.MR) (RAV.WExt.none (RAV.Beside.refl R.MR))
    R.equivariant R.viewGrows hr (hPre _ hh) hcur hj trivial
  refine ⟨hnf, fun B x V' m' he F => ?_⟩
  obtain ⟨B₁, x₁, V₁, m₁, pm, p', z₁, heq, hB, rfl, hj', hsub, hV, hq, hc⟩ := hex B x V' m' he F
  exact ⟨B₁, x₁, V₁, p', z₁, heq, hB, hj', hV, pm.1, pm.2, ⟨hq, hc⟩, hsub⟩

end Step1

end Ref

end SSA.Designated
