module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/WorldExit.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

theorem Good.proof_mono (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : Good MB semR W Qm Spm g D σ 𝒱 m d z)
    (hD : D ⊆ D') : Good MB semR W Qm Spm g D' σ 𝒱 m d z where
  prod := h.prod
  mem := h.mem
  ext := h.ext
  tree := h.tree
  safe _ hi := h.weaken_thr hQm hSpm hD hi
  hdls := h.hdls
  cells := h.cells
  free := h.free
  held := h.held
  thrD := h.thrD.trans hD
  zD := h.zD.trans hD
  vD := h.vD.trans hD

theorem Good.proof_done_frame (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {x : X} (hx : σ.Done x) :
    ∃ r pr : Part 𝔸 Mem Fml, (x, 𝒱.view Thr.main, d.pt Thr.main) ∈ Qm D ∧
      Join (d.pt Thr.main) r pr ∧ Join pr g z := by
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 (St.main_mem_threads σ))
  obtain ⟨r, -, hjr⟩ := hG.take (i := WSlot.env)
    (Finset.mem_erase.2 ⟨fun e => (by cases e), env_mem_wslots⟩)
  obtain ⟨pr, h1, h2⟩ := join_assoc' hj (join_comm hjr)
  exact ⟨r, pr, (h.done hx).1, h1, h2⟩

omit [Infinite 𝔸] in
/-- The names of a chain of steps, each with new names away from the names known, are away from
the names known at the start; and more names are known at the end. -/
private theorem chain_names {α : Type*} {F : α → Finset 𝔸} {a a' : α} {B : Finset 𝔸}
    (hc : Machine.Chain (fun a B a' => F a ⊆ F a' ∧ Disjoint B (F a)) a B a') :
    F a ⊆ F a' ∧ Disjoint B (F a) := by
  induction hc with
  | refl => exact ⟨Finset.Subset.refl _, Finset.disjoint_empty_left _⟩
  | step h1 _ ih =>
    exact ⟨h1.1.trans ih.1, Finset.disjoint_union_left.2 ⟨h1.2, ih.2.mono_right h1.1⟩⟩

theorem Good.proof_exits_frame (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR₀) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) (hx : RPoolExitsV MR₀ (σ, 𝒱) m B x V m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧
        𝒱.view Thr.main ≤ V₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ ∧
        MB.mem z₁.1 = m₁ := by
  obtain ⟨B₁, x₁, m₁, c₁, a₁, hch, hR, hd, heq⟩ :=
    RPoolExitsV.chain hE
      (fun c m (a : Finset 𝔸 × WData 𝔸 S Mem Fml X × Part 𝔸 Mem Fml) =>
        Good MB semR W Qm Spm g a.1 c.1 c.2 m a.2.1 a.2.2 ∧
          𝒱.view Thr.main ≤ c.2.view Thr.main)
      (fun a => a.1) (fun a B a' => a.1 ⊆ a'.1 ∧ Disjoint B a.1)
      (fun c m a B c' m' hG hs hB => by
        obtain ⟨D', d', z', hDD, h'⟩ := Good.step hW1 hQm hSpm hG.1 hs hB
        exact ⟨(D', d', z'), ⟨hDD, hB⟩, h', hG.2.trans (hs.view_main_le_of hvg)⟩)
      hx (a := (D, d, z)) ⟨h, le_rfl⟩
  obtain ⟨hDD, hBD⟩ := chain_names (F := fun a : Finset 𝔸 × WData 𝔸 S Mem Fml X ×
    Part 𝔸 Mem Fml => a.1) hch
  obtain ⟨r, pr, hq, h1, h2⟩ := hR.1.proof_done_frame hd
  exact ⟨B₁, x₁, _, m₁, a₁.1, _, r, pr, a₁.2.2, heq, hBD, hDD, hR.2, hq, h1, h2, hR.1.mem⟩

theorem proof_rSafeX_exits_frame (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR₀) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) [Nonempty Fml]
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p x Gx : Part 𝔸 Mem Fml} {V : RA.View 𝔸}
    (hs : RSafeX MR semR E Qm Spm D V c p) (hx : W.Inv x z.1) (hxg : Join x g Gx)
    (hj : Join p Gx z) (hh : z.2.1 = FMap.empty) (hc : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {y : X} {V' : RA.View 𝔸}
    (hex : RPoolExitsV MR₀ (St.init (Tree.forget c), Views.init V) (MB.mem z.1) B y V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (y, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧ V ≤ V₁ ∧
        (x₁, V₁, p₁) ∈ Qm D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ ∧ MB.mem z₁.1 = m₁ := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact Good.proof_exits_frame hE hW1 hvg hQm hSpm
    (Good.init (MB := MB) (W := W) (fun _ => F₀) (fun _ => F₀) hs hx hxg hj hh hc hz) hex

theorem proof_rSafeD_exits_frame [Nonempty Fml] (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR) {Q₁ : RPostQ 𝔸 Mem Fml X} {Sp₁ : RPostS 𝔸 Mem Fml}
    (hQ : ∀ D D', D ⊆ D' → Q₁ D ⊆ Q₁ D') (hSp : ∀ D D', D ⊆ D' → Sp₁ D ⊆ Sp₁ D')
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {V : RA.View 𝔸}
    (hs : RSafeD MR semR Q₁ Sp₁ D V c p) (hj : Join p g z) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {y : X}
    {V' : RA.View 𝔸} {n' : Mem}
    (hex : RPoolExitsV MR (St.init (Tree.forget c), Views.init V) z.1 B y V' n') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (D₁ : Finset 𝔸) (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (y, V', n') = Res.mk B₁ (x₁, V₁, z₁.1) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧ V ≤ V₁ ∧
        (x₁, V₁, p₁) ∈ Q₁ D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ := by
  obtain ⟨B₁, x₁, V₁, m₁, D₁, p₁, r, pr, z₁, heq, hB, hD, hV, hq, h1, h2, rfl⟩ :=
    proof_rSafeX_exits_frame (MB := Beside.refl MR) (W := WExt.none (Beside.refl MR)) hE hW1 hvg hQ hSp
      (rSafeX_none_iff.2 hs) trivial (join_comm (join_emp g)) hj hh hl hz hex
  exact ⟨B₁, x₁, V₁, D₁, p₁, r, pr, z₁, heq, hB, hD, hV, hq, h1, h2⟩

end RAV

end SSA
