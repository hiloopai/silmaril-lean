module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

section Step

variable {X : Type u} [Nominal 𝔸 X]

theorem RefNom.proof_of_step {s : Finset 𝔸} {c c₁ : Tree S.R X} {h : W}
    (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w) : M.RefNom s c₁ c h := by
  have r0 : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q →
      M.ARuns E D c h q ∅ ∅ c₁ h q := by
    rintro E D q ⟨w, hj⟩
    have r := ARuns.step (M := M) (E := E) (D := D) hj (hs _ w hj) hj
      (Finset.disjoint_empty_left D) (ARuns.refl (D ∪ ∅) c₁ h q)
    rwa [Finset.union_empty] at r
  refine ⟨fun E _ D q _ _ _ hf N q'' o ho => ?_, fun E _ D q _ _ _ hf q' hc => ?_,
    fun E _ D q _ _ _ hf q' hd => ?_, fun E _ D q _ _ _ hf hi => ?_⟩
  · obtain ⟨B, x, h', e, rfl⟩ := ho
    have r := (r0 E D q hf).trans (B₂ := B) (N₂ := N) (c₂ := Tree.ret x) (h₂ := h') (q₂ := q'')
      (by simpa using e.runs)
    rw [Finset.empty_union, Finset.empty_union] at r
    exact ⟨B, x, h', r.exits rfl, rfl⟩
  · exact (r0 E D q hf).covers_of (by simpa using hc)
  · exact (r0 E D q hf).divAt_of (by simpa using hd)
  · exact (r0 E D q hf).infs (by simpa using hi)

end Step

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {a c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEq.proof_refNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hteq : M.TEq sem Q Sp D a c' p)
    (hends : ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
      M.SegEnd D (Tree.cut c') p.1 D' (Sum.inr t) h' →
        ∃ (v : ThrKind.ArgF 𝔸 Fml .stop)
          (κ : ThrKind.Ret 𝔸 .stop → Tree (thrSigF 𝔸 Fml S).R X),
          t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .stop, v⟩ κ) :
    M.RefNom D (Tree.cut a) (Tree.cut c') p.1 := by
  have hF := hteq.unfold
  have hp1 : supp p.1 ⊆ D := supp_fst_sub hF.part
  have hca := Tree.supports_cut (𝔸 := 𝔸) hF.safe.supports
  have hcc := Tree.supports_cut (𝔸 := 𝔸) hF.safe'.supports
  have hnf' : ¬ M.Faults (Tree.cut c') p.1 := hF.safe'.not_faults_cut hE hI (join_emp p.1)
  refine RelHalf.refNom hI hW hca hcc hp1 (hF.seg.left.mono_exits ?_)
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, -⟩
  · rfl
  · have k' : AKnown E D₂ (Tree.cut c') p.1 q :=
      ⟨hN, hcc.mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
    obtain ⟨D', h₁', hx, -, -⟩ := ex'.segEnd hI hW hP (g := emp) k' hD₂ hcc hnf' (join_emp p.1)
    obtain ⟨v₀, κ₀, e5⟩ := hends D' t' h₁' hx
    rw [e4] at e5
    obtain rfl : k = .stop := Sum.inr.inj (Tree.node_kind_eq e5)
    obtain rfl : κ = κ' := funext fun r => nomatch (r : PEmpty)
    exact congrArg Sum.inr (Subtype.ext (e3.trans e4.symm))

end Machine

end SSA
