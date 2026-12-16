module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetySC.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.LawsRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.ThreadRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.SafetySub.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SafetyRuns.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open _root_.SSA.Guarded.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-! ## Validity -/

/-- A region is valid in the relation exactly if its tree is valid on runs, for a thread that
does not stop, from each part of the precondition, knowing the names of the environment and of the
part. -/
theorem scRuns_validReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (scRuns T).ValidReg L r P ↔ ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp q.1 ⊆ D →
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP (L.at γ) q.2) (fun _ => ∅) D (r.den γ) q.1 :=
  Iff.rfl

/-- The same for a label term, at each exit. -/
theorem scRuns_validLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    (scRuns T).ValidLab L t M ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP (L.at γ) q.2) (fun _ => ∅) D (t.den γ e) q.1 :=
  Iff.rfl

/-- What is valid for SC safety is valid on runs: safety gives validity on runs. -/
theorem scPart_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scPart T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A :=
  fun q hq D hD hK => SafeP.validP (h q hq D hD hK)

/-! ## The instance -/

section

variable {Sg : Specs I.toInterpretation} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- **Validity on runs is a safety relation of the partial mode**, for a model that is equivariant
and has (W1), whose actions invent no name and are local, and specifications that are valid: the
hypotheses of `scSafetyPart`. -/
def scRunsSafetyPart : Safety T Sg .part where
  toSafeRel := scRuns T
  knMono := scRuns_knMono
  ret := scRuns_ret
  cons := scRuns_cons
  seq := scRuns_seq hE hW1 hI hL
  frame := scRuns_frame hW1
  forget := scRuns_forget hE hW1
  loop _ := scRuns_loop hE hW1 hI hL
  loopT h := nomatch h
  op := scRuns_op hE hW1 hI hL hSg
  observe := scRuns_observe hE hW1 hI hL
  fork _ := scRuns_fork hE hW1 hI hL
  forkT h := nomatch h
  join _ := scRuns_join hE hW1 hI hL
  joinT h := nomatch h
  detach := scRuns_detach hE hW1 hI hL
  newlock := scRuns_newlock hE hW1 hI hL
  acquire := scRuns_acquire hE hW1 hI hL
  release := scRuns_release hE hW1 hI hL
  destroy := scRuns_destroy hE hW1 hI hL

/-- **The moded safety relation with validity on runs at the partial mode.**  The total mode has
the relation of today (`scSafetyTot`).  What is valid in the total mode is safe, and so valid on
runs. -/
def scRunsSafety : Safety.Moded T Sg where
  rel
    | .part => scRunsSafetyPart hE hI hW1 hL hSg
    | .tot => scSafetyTot hE hI hW1 hL hSg
  forget := fun h => scPart_validAt_runs (scTot_forget h)

end

/-! ## (sub) -/

/-- **(sub) for validity on runs, along the order of pools of today**: if `c ≤ c'` at the part of the
holding, for a thread that does not stop, and `c'` is valid on runs, then `c` is
(`LeS.validRuns`). -/
theorem scRuns_sub_le (hW1 : NomSepAlg.W1 𝔸 W) :
    (scRuns T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => _root_.SSA.Pool.LeRev I.Mt T.sem D c c' q.1 :=
  fun _ hle h =>
    _root_.SSA.Pool.LeSRev.validRuns hW1 (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h) hle h

/-- **(sub) for validity on runs, along the order on runs** with the stuck clause
(`LeR.validRuns`). -/
theorem scRuns_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scRuns T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => _root_.SSA.Pool.LeRet I.Mt T.sem D c c' q.1 :=
  fun _ hle h => _root_.SSA.Pool.LeR.validRuns hW1 (fun _ _ _ _ _ _ h => h) hle h

end Ref

end SSA.Guarded
