module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.ValidTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ValidTot.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section Rel

variable {l k k' : S.LTy}

/-- The postcondition of a tree that goes on from an exit of another. -/
theorem postPT_set_subset (Post : PostL T l) (o : Obs) {O O' : Finset ℕ}
    (h : o = Obs.none → O' = O) (O'' : Finset ℕ) :
    postPT Post (o.set O') O' O'' ⊆ postPT Post o O O'' :=
  proof_postPT_set_subset Post o h O''

theorem supports_postPT {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs)
    (O O' : Finset ℕ) : Supports (↑s : Set 𝔸) (postPT Post o O O') :=
  proof_supports_postPT h o O O'

/-- Safety in the total mode is safety in the partial mode. -/
theorem _root_.SSA.Designated.SC.SafePT.safeP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafePT Post D c q m O) :
    SafeP Post D c q :=
  Machine.SafeDRev.conseq (Machine.SafeDTotRev.safeD h) (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩)
    fun _ _ ⟨_, hy⟩ => hy.elim

/-- **(mode)**: what is valid in the total mode is valid in the partial mode. -/
theorem scTot_forget {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scPart T).ValidAt Post s c A := fun q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows (q : LPart 𝔸 W T.Fml).2
  exact (h q hq D hD hqD m O ha).safeP

/-- At an exit the names of the part are known, if they are at the start. -/
theorem _root_.SSA.Designated.SC.SafePT.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {s D : Finset 𝔸}
    {Post : PostL T l} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hP : PostSupp s Post) (hD : s ⊆ D) (hq : supp q.1 ⊆ D)
    (h : SafePT Post D c q m O) :
    I.Mt.SafeDTotRev True T.sem T.lvl (Machine.namesPostT (postPT Post q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  _root_.SSA.Designated.SC.SafePT.proof_names hE hW1 hP hD hq h

/-- The frame law, at a part beside a part of the frame. -/
theorem _root_.SSA.Designated.SC.SafePT.frame {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafePT Post D c q m O)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafePT (fun e => SepAlg.star (Post e) F) D c qf m O :=
  _root_.SSA.Designated.SC.SafePT.proof_frame h hf hj ha

/-! ### The laws -/

theorem scTot_knMono : (scTot T).KnMono := fun h hK => hK.trans h

theorem scTot_ret : (scTot T).Ret :=
  proof_scTot_ret

theorem scTot_cons : (scTot T).Cons := fun hP h m O ha =>
  Machine.SafeDTotRev.conseq (h m O ha) (fun _ _ y ⟨hy, h2⟩ => ⟨hP y.1 hy, h2⟩) fun _ _ => subset_rfl

/-- Sequencing.  The second tree is safe from each part of an exit of the first, knowing its
names, with the lockset of the exit. -/
theorem scTot_seq (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scTot T).Seq :=
  proof_scTot_seq hE hW1

theorem scTot_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTot T).Frame := fun h hq hqD m O ha => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact SafePT.frame (h q₁ hq₁ ((supp_left_of_join hW1 hj).trans hqD) m O (ha.left hj.2)) hf hj ha

theorem scTot_forget_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTot T).Forget :=
  proof_scTot_forget_names hE hW1

/-- The loop law of the total mode.  The names of the variant are not known to the thread: the
body is safe knowing them, and they are forgotten.  So the invariant of the loop is `M` at a
variant moved by a permutation of names. -/
theorem scTot_loopT (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scTot T).LoopT :=
  proof_scTot_loopT hE hW1

end Rel

end Ref

end SSA.Designated
