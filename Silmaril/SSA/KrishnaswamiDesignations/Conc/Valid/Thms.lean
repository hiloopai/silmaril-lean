module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Valid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

open _root_.SSA.Designated.SC

section Rel

variable {l k k' : S.LTy}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem _root_.SSA.Designated.SC.SafeP.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {s D : Finset 𝔸}
    {Post : PostL T l} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hP : PostSupp s Post)
    (hD : s ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeP Post D c q) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postP Post q.2)) (fun _ => ∅) D c q.1 :=
  _root_.SSA.Designated.SC.SafeP.proof_names hE hW1 hP hD hq h

/-- The frame law, at a part beside a part of the frame. -/
theorem _root_.SSA.Designated.SC.SafeP.frame {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (h : SafeP Post D c q) {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F)
    (hj : Join q f qf) : SafeP (fun e => SepAlg.star (Post e) F) D c qf :=
  _root_.SSA.Designated.SC.SafeP.proof_frame h hf hj

/-- The names of one side of a join are names of the whole. -/
theorem supp_left_of_join (hW1 : NomSepAlg.W1 𝔸 W) {q f qf : LPart 𝔸 W T.Fml}
    (hj : Join q f qf) : supp (𝔸 := 𝔸) q.1 ⊆ supp qf.1 := by
  rw [part_W1 hW1 _ _ _ hj.1]
  exact Finset.subset_union_left

/-! ### The laws -/

theorem scPart_knMono : (scPart T).KnMono := fun h hK => hK.trans h

theorem scPart_ret : (scPart T).Ret :=
  proof_scPart_ret

theorem scPart_cons : (scPart T).Cons :=
  proof_scPart_cons

theorem scPart_seq (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Seq :=
  proof_scPart_seq hE hW1

theorem scPart_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Frame := fun h hq hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact SafeP.frame (h q₁ hq₁ ((supp_left_of_join hW1 hj).trans hqD)) hf hj

theorem scPart_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Forget :=
  proof_scPart_forget hE hW1

/-- The loop law: `M` is an invariant of the body. -/
theorem scPart_loop (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Loop :=
  proof_scPart_loop hE hW1

end Rel

/-! ## The laws at a stoup type

They are the laws of the relation at the postcondition of a stoup type. -/

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem _root_.SSA.Designated.SC.SafeAt.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (h : SafeAt L γ D c q)
    (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c q.1 :=
  SafeP.names hE hW1 (postSupp_at L γ) hD hq h

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names. -/
theorem _root_.SSA.Designated.SC.SafeAt.bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (hc : SafeAt M γ D c q)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → SafeAt L γ D' (d x) q') :
    SafeAt L γ D (Tree.bind c d) q :=
  scPart_seq hE hW1 hd (postSupp_at M γ) hD hq hc fun x q' D' hDD hx hK' hq' =>
    hk x q' hq' D' (Finset.union_subset (hD.trans hDD) hx) hK'

/-- A stronger stoup. -/
theorem _root_.SSA.Designated.SC.SafeAt.narrow {L' : LTyR T.parts Γ l} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : SafeAt L γ D c q) (hL : ∀ e, L.at γ e ⊆ L'.at γ e) :
    SafeAt L' γ D c q :=
  scPart_cons hL h

/-- The frame rule. -/
theorem _root_.SSA.Designated.SC.SafeAt.frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAt L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAt (L.star F) γ D c qf :=
  _root_.SSA.Designated.SC.SafeAt.proof_frame h hf hj

end Laws

end Ref

end SSA.Designated
