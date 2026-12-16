module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- The postcondition of a region whose part has the obligation token `o`: at an exit the part,
with the token at some lockset, is in the assertion of the exit. -/
def postDD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) :
    Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1}

theorem postD_setD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ) :
    postDD16 L γ (o.set O) = postDD16 L γ o := by
  ext y
  show (∃ O', _) ↔ ∃ O', _
  simp only [Obs.set_set]

theorem postD_wkD16 {A : S.Ty} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs) :
    postDD16 (L.wk (A := A)) γ o = postDD16 L γ.1 o := by
  ext y
  show (∃ O', _ ∈ (L.wk (A := A)).at γ y.1) ↔ ∃ O', _
  simp only [LTyRD16.at_wk]

/-- The postcondition of a region is supported by the names of the environment. -/
theorem supports_postDD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postDD16 L γ o) :=
  supports_set fun π hπ y ⟨O', hy⟩ => ⟨O', by
    have := LTyRD16.at_smul_mem π L γ y.1 _ hy
    rwa [smul_eq_of_fixes_supp hπ] at this⟩

/-- The empty set of parts is supported by every set. -/
theorem supports_emptyPartsD16 (s : Set 𝔸) : Supports s (∅ : Set (Part 𝔸 W T.Fml)) :=
  supports_set fun _ _ _ h => h.elim

/-- The tree `c` is safe with the part `q` of the calculus, knowing `D`, for the postcondition of
`L` and the empty postcondition of `stop`. -/
def SafeAtD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D c q.1

/-- `Γ | k : L ⊨ r : P`, in the partial mode and with the effect left out.  The names known have
those of the environment and of the part. -/
def CValidRegD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    SafeAtD16 L γ D (r.den γ) q

/-- `Γ | k : L ⊨ t : M`, in the partial mode and with the effects left out.  The names known have
those of the environment, of the exit and of the part. -/
def CValidLabD16 {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTmD16 T Γ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → SafeAtD16 L γ D (t.den γ e) q

end Ref

end SSA
