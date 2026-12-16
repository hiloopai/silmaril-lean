module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawBase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawBase.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem SafeDRev.proof_thrF_of_bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
    {a : Tree S.R X} {p : Part 𝔸 W Fml} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a) p := by
  refine ⟨fun Q₁ Sp₁ D₁ c₁ p₁ => ∃ a : Tree S.R X, Q₁ = (fun _ => Set.univ) ∧
      Sp₁ = (fun _ => ∅) ∧ c₁ = Tree.thrF a ∧ Supports (↑D₁ : Set 𝔸) a ∧
      M.SafeDRev sem Q' Sp D₁ (Tree.bind (Tree.thrF a) d) p₁, ⟨a, rfl, rfl, rfl, ha, hs⟩, ?_⟩
  rintro _ _ D _ p ⟨a, rfl, rfl, rfl, ha, hs⟩
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) ha
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.thrF_bot]
    exact safeDF_botRev
  · rw [Tree.thrF_ret] at hsup ⊢
    exact safeDF_retRev hsup trivial
  · rw [Tree.thrF_node_mk] at hsup hs ⊢
    rw [Tree.bind_node] at hs
    refine safeDF_baseRev hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := hs.unfold.base k v _ rfl g w hj
    refine ⟨hnf, fun B b w' hstep hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
    refine ⟨h', hj', κ b, rfl, rfl, rfl, ?_, hr⟩
    refine Tree.supports_sub_of_supports ha
      (Finset.subset_union_left.trans Finset.subset_union_left)
      ((supp_supports b).mono (Finset.coe_subset.2 fun n hn => ?_))
    refine Finset.mem_union_right _ ?_
    rw [supp_prod]
    exact Finset.mem_union_left _ hn

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

theorem proof_poolEqAt_of_agreeRev (hB : PoolBridgeRev T) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ l .reg} {P : CAssn T Γ} (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P)
    (h : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
        s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
        Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
        (Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a) q.1 →
          Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)) :
    PoolEqAt s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s.den γ) q.1 :=
    safeD_univRev (hv γ q hq D hD hqD)
  have s2 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s'.den γ) q.1 :=
    safeD_univRev (hv' γ q hq D hD hqD)
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have t1 := Machine.SafeDRev.proof_thrF_of_bind ha s1
  have t2 := Machine.SafeDRev.proof_thrF_of_bind ha' s2
  have eq := hB hqD ha ha' t1 t2 (hag t1 t2)
  have r := Pool.EquivRev.bind_left hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq s1 s2
  exact ⟨r.1.shows, r.2.shows⟩

end Ref

end SSA
