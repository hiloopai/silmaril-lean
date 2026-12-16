module

public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Validity of the typings with threads, and the structural rules (notes/concurrent/model.md 5.12)

The typing judgements, in the partial mode and with the effects left out.  A region of type `P` is
safe, with the split determined (`SafeD`), with every part of `P`, knowing the names of the
environment and of the part.

* `Obs.exists_set`.
* `postD L γ o`: the postcondition of a region whose part has the obligation token `o`.  At the
  exit `x` with the part `p` it asks `(p, o[O'])` to be in `L @ x`, for some lockset `O'`.  `postD_set`,
  `postD_wk`, `supports_postD`.
* `SafeAt L γ D c q`: the tree `c` is safe with the part `q` of the calculus, knowing `D`, for the
  postcondition of `L`, and for the empty postcondition of `stop`.
* `CValidReg L r P`: `Γ | k : L ⊨ r : P`.  `CValidLab L t M`: `Γ | k : L ⊨ t : M`.  The names known have those
  of the environment and of the part.
* `SafeAt.names`: at an exit the names of the part are known.  `SafeAt.bind`, `SafeAt.frame`,
  `SafeAt.narrow`.
* One lemma for each typing rule that needs no property of an action, of a ghost step or of a
  thread node, and binds no ghost variable: stoup-var, &-elim, &-intro, ⊤-intro, ⇒-intro, fix,
  stoup-let, sub, narrow, meet, frame; jump, let, let-pair, case, abort, conseq, ∨, ⊥.

The lockset is not tracked here: safety with the split determined has none.  So the postcondition
asks for some lockset at the exit, where the note asks for the lockset of the thread.  In the
partial mode the lockset constrains nothing.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Obs

/-- A token is itself with some lockset. -/
theorem exists_set (o : Obs) : ∃ O, o.set O = o := by
  cases o with
  | none => exact ⟨∅, rfl⟩
  | obs m O => exact ⟨O, rfl⟩

end Obs

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The names of a value support the tree that returns it. -/
theorem supports_ret_of {R : ActSig.{0}} [∀ k, Nominal 𝔸 (R.Arg k)] [∀ k, Nominal 𝔸 (R.Ret k)]
    {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {x : X} (h : supp x ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree R.R X) := fun π hπ => by
  rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (h ha)]

/-- A support of the tree that returns a value has the names of the value. -/
theorem supp_of_supports_ret {R : ActSig.{0}} [∀ k, Nominal 𝔸 (R.Arg k)]
    [∀ k, Nominal 𝔸 (R.Ret k)] {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {x : X}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree R.R X)) : supp x ⊆ D :=
  supp_subset fun π hπ => Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))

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
def SafeAt {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeD T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1

/-- `Γ | k : L ⊨ r : P`, in the partial mode and with the effect left out.  The names known have
those of the environment and of the part. -/
def CValidReg {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    SafeAt L γ D (r.den γ) q

/-- `Γ | k : L ⊨ t : M`, in the partial mode and with the effects left out.  The names known have
those of the environment, of the exit and of the part. -/
def CValidLab {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → SafeAt L γ D (t.den γ e) q

end Ref

end SSA
