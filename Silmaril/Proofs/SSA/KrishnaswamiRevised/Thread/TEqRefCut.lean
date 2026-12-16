module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {a c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEqRev.proof_refNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hteq : M.TEqRev sem Q Sp D a c' p)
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
