module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Safety.Thms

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

/-- The postcondition of a region whose part has the obligation token `o`: at an exit the part,
with the token at some lockset, is in the assertion of the exit. -/
def postD {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) :
    Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1}

theorem postD_set {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ) :
    postD L γ (o.set O) = postD L γ o := by
  ext y
  show (∃ O', _) ↔ ∃ O', _
  simp only [Obs.set_set]

theorem postD_wk {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs) :
    postD (L.wk (A := A)) γ o = postD L γ.1 o := by
  ext y
  show (∃ O', _ ∈ (L.wk (A := A)).at γ y.1) ↔ ∃ O', _
  simp only [LTyR.at_wk]

/-- The postcondition of a region is supported by the names of the environment. -/
theorem supports_postD {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postD L γ o) :=
  supports_set fun π hπ y ⟨O', hy⟩ => ⟨O', by
    have := LTyR.at_smul_mem π L γ y.1 _ hy
    rwa [smul_eq_of_fixes_supp hπ] at this⟩

/-- The empty set of parts is supported by every set. -/
theorem supports_emptyParts (s : Set 𝔸) : Supports s (∅ : Set (Part 𝔸 W T.Fml)) :=
  supports_set fun _ _ _ h => h.elim

/-- The tree `c` is safe with the part `q` of the calculus, knowing `D`, for the postcondition of
`L` and the empty postcondition of `stop`. -/
def _root_.SSA.Designated.SC.SafeAt {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1

open _root_.SSA.Designated.SC

/-- `Γ | k : L ⊨ r : P`, in the partial mode and with the effect left out.  The names known have
those of the environment and of the part. -/
def _root_.SSA.Designated.SC.CValidReg {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    SafeAt L γ D (r.den γ) q

/-- `Γ | k : L ⊨ t : M`, in the partial mode and with the effects left out.  The names known have
those of the environment, of the exit and of the part. -/
def CValidLab {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → SafeAt L γ D (t.den γ e) q

/-! ## SC safety in the partial mode, as a safety relation (notes/concurrent/safety.md 4.1) -/

section Rel

variable {l k k' : S.LTy}

/-- The postcondition of a tree whose part has the obligation token `o`, for any family of sets
of parts of the calculus.  `postD L γ o` is `postP (L.at γ) o`. -/
def postP (Post : PostL T l) (o : Obs) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Post y.1}

theorem postP_set (Post : PostL T l) (o : Obs) (O : Finset ℕ) :
    postP Post (o.set O) = postP Post o := by
  ext y
  show (∃ O', _) ↔ ∃ O', _
  simp only [Obs.set_set]

theorem supports_postP {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs) :
    Supports (↑s : Set 𝔸) (postP Post o) :=
  supports_set fun π hπ y ⟨O', hy⟩ => ⟨O', h π hπ y.1 _ hy⟩

/-- SC safety in the partial mode, for any postcondition: `SafeAt L γ D c q` is
`SafeP (L.at γ) D c q`. -/
def _root_.SSA.Designated.SC.SafeP (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml)
    : Prop :=
  I.Mt.SafeDRev T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

variable (T) in
/-- **The safety relation of SC in the partial mode**: a holding is a part of the calculus. -/
def scPart : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe := SafeP

end Rel

end Ref

end SSA.Designated
