module

import Silmaril.SSA.KrishnaswamiBridge.Thms

/-! Silmaril clients of Neel Krishnaswami’s signature and thread proofs at `e62cbca4`. -/

open SSA Nom
open scoped ProdAlg

section Models

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

-- Derive a support bound before providing any machine or formula interpretation.
example {J : Ref.Interpretation 𝔸 S W} (N : Ref.ThrNames J) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.lckN.of a) ⊆ {a} := N.lckN.supp_of a

-- The earlier erased equality can read the grouped designations definitionally.
example {I : Ref.Structured.Model 𝔸 S W} (T : Ref.Structured.ThrModel I) :
    (Structured.ESig.ofDes S T.des).flat =
      ESig.ofFlip S I.flat.flip I.flat.loc T.flat.tid T.flat.lck := rfl

example {I : Ref.ModelD16 𝔸 S W} (T : Ref.ThrModelD16 I) :
    T.structured.flat.parts = T.parts := rfl

example (I : Ref.ModelD16 𝔸 S W) :
    Ref.ModelD16.ofInterpretation I.toInterpretation I.mach I.flip I.flip_step = I := rfl

end Models

section Thread

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

-- The thread faults from a failed local read even if adding another thread's
-- memory would allow the action to run. No assumption on the whole is needed.
example {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {D : Finset 𝔸} (h : M.step ⟨k, v⟩ p.1 = none) :
    SC.Pool.ThrFault M sem D (SSA.Tree.node ⟨.inl k, v⟩ κ) p o :=
  SC.Pool.ThrFault.of_step_none h

-- The order equation holds and the additional stuck observation fails
-- for the same two programs.
open SSA.Ref SSA.Std in
example (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) (D : Finset 𝔸) :
    CEqReg9BA (poolEqD16 𝔸) n1Ty (CTm9BA.choice n1L n1R) n1R n1Pre ∧
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ,
      ¬ SC.Pool.ShowsStuckS (modelD16 𝔸).Mt (thrD16 𝔸).sem (fun _ => ∅)
          D (n1L.den γ) (n1R.den γ) q.1 :=
  ⟨SC.Std.n1_le, SC.Std.n1_not_showsStuckS γ D⟩

end Thread

-- An ordinary tree placed in the atomic stage has no atomic node,
-- and the two orders of forgetting and relabelling give the same tree.
open RAV.Atomic in
example {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
    (c : Tree (thrSigF 𝔸 Fml (SC.Std.asig 𝔸)).R X) :
    NoAt (inStage c) ∧
      Tree.forget (inStage c) = Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c) :=
  ⟨noAt_inStage c, forget_inStage c⟩
