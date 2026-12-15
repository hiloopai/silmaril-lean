module

public import Silmaril.SSA.Krishnaswami.Seg.SegDagger.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegDagger

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegDagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {sc : Finset 𝔸} {f : X → FsTree 𝔸 S (Y ⊕ X)}

local notation "𝓕" => (fun (x : X) (p : W × E.FsQ) => M.segFam E G (f x) p)

local notation "𝓡" => Machine.rsys M (fun x => Subtype.val (f x)) E

section Rounds

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
  (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)

include hE hI hW hN hf

/-- A round of `rsys` is a round at the classes; its flag is the second mark. -/
theorem round_of_move {u u' : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))} {b : Bool}
    (hR : RC G sc u k) (hm : (𝓡).move u b u') :
    ∃ (m : Seg.Mark) (k' : Res 𝔸 (X × (W × E.FsQ))), m.marked = b ∧
      (m, Sum.inr k') ∈ (Seg.body 𝓕 k).ex ∧ RC G sc u' k' :=
  proof_round_of_move hE hI hW hN hf hR hm

/-- A round at the classes is a round of `rsys`. -/
theorem move_of_round {u : Finset 𝔸 × X × W × E.Q} {k k' : Res 𝔸 (X × (W × E.FsQ))}
    {m : Seg.Mark} (hR : RC G sc u k) (hm : (m, Sum.inr k') ∈ (Seg.body 𝓕 k).ex) :
    ∃ u', (𝓡).move u m.marked u' ∧ RC G sc u' k' :=
  proof_move_of_round hE hI hW hN hf hR hm

/-- A run of rounds of `rsys` is a run of rounds at the classes. -/
theorem reach_of_rsys {u u' : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hr : (𝓡).Reach u u') :
    ∃ (m : Seg.Mark) (k' : Res 𝔸 (X × (W × E.FsQ))),
      Seg.Obs.Reach (Seg.body 𝓕) m k k' ∧ RC G sc u' k' :=
  proof_reach_of_rsys hE hI hW hN hf hR hr

/-- A run of rounds at the classes is a run of rounds of `rsys`; if it is marked, one of the
rounds is. -/
theorem rsys_of_reach {m : Seg.Mark} {k k' : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m k k') :
    ∀ u : Finset 𝔸 × X × W × E.Q, RC G sc u k → ∃ u', RC G sc u' k' ∧ (𝓡).Reach u u' ∧
      (m.marked = true → ∃ u₁ u₂, (𝓡).Reach u u₁ ∧ (𝓡).move u₁ true u₂ ∧ (𝓡).Reach u₂ u') :=
  proof_rsys_of_reach hE hI hW hN hf hr

/-- An infinite run of rounds is, at the classes, infinitely many marked rounds. -/
theorem infM_of_rsys {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hi : (𝓡).Inf u) : Seg.Obs.InfM (Seg.body 𝓕) k :=
  proof_infM_of_rsys hE hI hW hN hf hR hi

/-- Infinitely many marked rounds at the classes are an infinite run of rounds. -/
theorem rsys_of_infM {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hi : Seg.Obs.InfM (Seg.body 𝓕) k) : (𝓡).Inf u :=
  proof_rsys_of_infM hE hI hW hN hf hR hi

/-- A round with an infinite run, or that exits the loop to an infinite run of the environment,
is infinite at the classes. -/
theorem body_inf_of_term {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (ht : M.ATerm (fun x => (f x).1) E u) : (Seg.body 𝓕 k).inf :=
  proof_body_inf_of_term hE hI hW hN hf hR ht

/-- Rounds at the classes to a round that is infinite: an infinite run of `c† x`. -/
theorem ainfs_of_reach {m : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m k k₁) :
    (Seg.body 𝓕 k₁).inf → ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
      LRep (E := E) G sc D C x p →
      M.AInfs E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1 :=
  proof_ainfs_of_reach hE hI hW hN hf hr

end Rounds

/-- **(G3), iteration.**  What the runs of `f† x` beside `E` show is the iteration of what the
runs of the bodies show. -/
theorem segFam_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : FsTree.Adm f) (x : X) (p : W × E.FsQ) :
    M.segFam E G (FsTree.dagger f x) p =
      Seg.ndagger (E.nenv hN).div (fun x p => M.segFam E G (f x) p) x p :=
  proof_segFam_dagger hE hI hW hN hf x p

/-- **(G3), iteration**, for the elements of the segments. -/
theorem segEl_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {f : X → FsTree 𝔸 S (Y ⊕ X)} (x : X) (hf : FsTree.Adm f) :
    segEl hE hI hW hN (FsTree.dagger f x) =
      Seg.NSeg.dagger (fun x => segEl hE hI hW hN (f x)) x := by
  refine Subtype.ext ?_
  rw [Seg.NSeg.dagger_val (adm_segEl hE hI hW hN hf)]
  exact funext fun p => segFam_dagger hE hI hW hN hf x p

end Machine

end SSA
