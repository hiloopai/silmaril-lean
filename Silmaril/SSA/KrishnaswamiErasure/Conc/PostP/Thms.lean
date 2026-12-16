module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Safety.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/PostP.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {l : S.LTy}

/-- The postcondition of a tree whose part has the obligation token `o`, for any family of sets
of parts of the calculus.  `postD L γ o` is `poolPost (L.at γ) o`. -/
def poolPost (Post : PostL T l) (o : Obs) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Post y.1}

theorem poolPost_set (Post : PostL T l) (o : Obs) (O : Finset ℕ) :
    poolPost Post (o.set O) = poolPost Post o := by
  ext y
  show (∃ O', _) ↔ ∃ O', _
  simp only [Obs.set_set]

theorem supports_poolPost {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs) :
    Supports (↑s : Set 𝔸) (poolPost Post o) :=
  supports_set fun π hπ y ⟨O', hy⟩ => ⟨O', h π hπ y.1 _ hy⟩

end Ref

end SSA.Designated
