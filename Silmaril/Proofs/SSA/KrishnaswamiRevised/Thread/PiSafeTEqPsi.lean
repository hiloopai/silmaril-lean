module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEqPsi.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEqPsi.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

theorem TEqRev.proof_cut_rel (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {De : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hteq : M.TEqRev sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p) (hj : Join p.1 g w) :
    M.RelNom (fun G e e' _ => ∃ h', EndRel sem (M.TEqRev sem) (fun _ => Set.univ)
        (fun _ => Set.univ) G e e' (h', p.2))
      (De ∪ supp g ∪ supp w) (Tree.cut c) (Tree.cut c') w := by
  have hF := (hteq.weaken (D' := De ∪ supp g) Finset.subset_union_left
    (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)).unfold
  exact (RelNom.cut_frameRev hI hW hj Finset.subset_union_right (supp_fst_sub hF.part) hF.safe
    hF.safe' hF.seg).mono Finset.subset_union_left fun _ _ _ _ ⟨h', _, hρ, _⟩ => ⟨h', hρ⟩

theorem proof_keepsSeg_nbRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    KeepsSegRev M sem (psiNb M) gen := by
  intro X _ Q Sp D De D'' c c' p hDe hD'' hsafe hp hp'' hteq hpi g w hj
  refine ⟨hsafe.not_faults_cut hE hI hj, ?_⟩
  have hΨ : psiNb M _ De (Tree.cut c') p.1 := psiNb_mono hpi.unfold.seg hD''
  have hnb := NbAt.of_relNom (D := De ∪ supp g) (hteq.proof_cut_rel hI hW hj)
    ((hΨ g w hj).2.mono Finset.subset_union_left)
  exact NbAt.forget hE (Tree.supports_cut hsafe.supports) (hnb.mono Finset.subset_union_right)

theorem PiSafeRev.proof_end_eq {Ψ : M.SegPred} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    {D D₂ : Finset 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hpi : M.PiSafeRev sem Ψ gen Q Sp D c' p) {e' : Tree.End 𝔸 Fml S X} {h₂ : W}
    (hx' : M.SegEnd D (Tree.cut c') p.1 D₂ e' h₂) {e : Tree.End 𝔸 Fml S X} {G : Finset 𝔸}
    {q : Part 𝔸 W Fml}
    (hrel : EndRel sem (M.TEqRev sem) (fun _ => Set.univ) (fun _ => Set.univ) G e e' q) :
    e = e' := by
  rcases e' with x | t'
  · rcases hrel with ⟨x₁, rfl, e2⟩ | ⟨_, _, _, _, _, _, -, e2, -⟩
    · exact e2.symm
    · cases e2
  · obtain ⟨k, v, κ', ht'⟩ := hx'.thr_of_cut hpi.supports
    obtain rfl := hgen k v _ ((hpi.unfold.node D₂ t' h₂ hx').1 _ κ' ht')
    rcases hrel with ⟨x₁, -, e2⟩ | ⟨t, t₁', k₁, v₁, κ, κ₁', rfl, e2, e3, e4, -⟩
    · cases e2
    · obtain rfl := Sum.inr.inj e2
      rw [ht'] at e4
      obtain rfl : ThrKind.stop = k₁ := Sum.inr.inj (Tree.node_kind_eq e4)
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e4
      have : t = t' := Subtype.ext (by
        rw [e3, ht']
        congr 1
        funext r
        exact r.elim)
      rw [this]

theorem proof_keepsSeg_roRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSegRev M sem M.psiRo gen := by
  intro X _ Q Sp D De D'' c c' p hDe hD'' hsafe hp hp'' hteq hpi g w hj
  have hF := hteq.unfold
  have hΨ' : M.psiRo _ D'' (Tree.cut c') p.1 := hpi.unfold.seg
  refine ⟨hsafe.not_faults_cut hE hI hj, ?_⟩
  have hr := hteq.proof_cut_rel hI hW hj
  have hs'' : D'' ∪ supp w ⊆ De ∪ supp g ∪ supp w :=
    Finset.union_subset_union_left (hD''.trans Finset.subset_union_left)
  have hcs : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸) (Tree.cut c) :=
    supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
      (Tree.supports_cut hF.safe.supports)
  have hcs' : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸) (Tree.cut c') :=
    supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
      (Tree.supports_cut hF.safe'.supports)
  have hcD : Supports (↑(D ∪ supp w) : Set 𝔸) (Tree.cut c) :=
    supports_mono Finset.subset_union_left (Tree.supports_cut hsafe.supports)
  have hws : supp w ⊆ De ∪ supp g ∪ supp w := Finset.subset_union_right
  have hbot : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸)
      (⊥ : Tree S.R (Tree.End 𝔸 Fml S X)) := fun π _ => Tree.smul_bot π
  rcases (hΨ' g w hj).2 with h0 | ⟨e', h1⟩
  · -- the first segment of `c'` agrees with `⊥`: it has no exit, so nor has that of `c`
    left
    have r0 := (agreeNom_iff_relNom hE hI hW hcs' hbot hws).1 (h0.mono hs'')
    have r : M.RelNom (fun _ x x' _ => x = x') (De ∪ supp g ∪ supp w) (Tree.cut c) ⊥ w :=
      (hr.trans r0).mono_exits fun E _ D₁ q _ _ _ _ B N x h₁ q₁ B' x' _ ex' _ =>
        (AExits.not_bot ex').elim
    exact ((agreeNom_iff_relNom hE hI hW hcs hbot hws).2 r).forget hE hI hW hcD
      (fun π _ => Tree.smul_bot π) Finset.subset_union_right
  · -- it agrees with `ret e'`: `e'` is an exit or a `stop`, so an end related to it is `e'`
    right
    refine ⟨e', ?_⟩
    obtain ⟨D₂, hx'⟩ :=
      h1.segEnd hE hW hP (Tree.supports_cut hpi.supports) (psiRo_safe hΨ') hj
    have h1s := h1.mono hs''
    have hret : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸)
        (Tree.ret e' : Tree S.R (Tree.End 𝔸 Fml S X)) :=
      supports_ret_of_supp (h1s.supp_ret hI hW hcs' hws)
    have r1 := (agreeNom_iff_relNom hE hI hW hcs' hret hws).1 h1s
    have r : M.RelNom (fun _ x x' _ => x = x') (De ∪ supp g ∪ supp w) (Tree.cut c)
        (Tree.ret e') w :=
      (hr.trans r1).mono_exits fun E _ D₁ q _ _ _ _ B N x h₁ q₁ B' x' _ ex' hc => by
        obtain ⟨G₁, G₂, e₂, -, ⟨h₂, hrel⟩, he₂⟩ := hc
        obtain ⟨-, hx, -⟩ := ex'.of_ret
        rw [hx]
        rw [he₂, hx] at hrel
        exact hpi.proof_end_eq hgen hx' hrel
    exact ((agreeNom_iff_relNom hE hI hW hcs hret hws).2 r).forget_ret hE hI hW hcD
      Finset.subset_union_right

theorem proof_keepsSeg_detRev (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) : KeepsSegRev M sem (psiDet M) gen := by
  intro X _ Q Sp D De D'' c c' p hDe hD'' hsafe hp hp'' hteq hpi
  have hF := hteq.unfold
  have hΨ' : psiDet M _ D'' (Tree.cut c') p.1 := hpi.unfold.seg
  rw [psiDet_iff]
  intro g w hj
  have hr := hteq.proof_cut_rel hI hW hj
  have hcs : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸) (Tree.cut c) :=
    supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
      (Tree.supports_cut hF.safe.supports)
  have hcs' : Supports (↑(De ∪ supp g ∪ supp w) : Set 𝔸) (Tree.cut c') :=
    supports_mono (Finset.subset_union_left.trans Finset.subset_union_left)
      (Tree.supports_cut hF.safe'.supports)
  have hws : supp w ⊆ De ∪ supp g ∪ supp w := Finset.subset_union_right
  have r : M.RelNom (fun _ x x' _ => x = x') (De ∪ supp g ∪ supp w) (Tree.cut c)
      (Tree.cut c') w :=
    hr.mono_exits fun E _ D₁ q hsD hN hq _ B N x h₁ q₁ B' x' _ ex' hc => by
      obtain ⟨h₂', hrel⟩ := hc
      have kn : AKnown E D₁ (Tree.cut c') w q :=
        ⟨hN, supports_mono hsD hcs', hws.trans hsD, hq⟩
      obtain ⟨D₂, h₂, hx', -, -⟩ := ex'.segEnd hI hW hP kn
        ((hD''.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans hsD)
        (Tree.supports_cut hpi.supports) (psiDet_safe hΨ') hj
      exact hpi.proof_end_eq hgen hx' hrel
  exact ((agreeNom_iff_relNom hE hI hW hcs hcs' hws).2 r).oneOut hE hI hcs hcs'
    (hsafe.not_faults_cut hE hI hj) (psiDet_iff.1 hΨ' g w hj)

end Machine

end SSA
