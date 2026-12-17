module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankDeterministic
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankContext
public import Silmaril.SSA.Refinement.Outer.Runs.Thms

/-!
# Determinacy in the finer run order

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

open Pool.UniformSwap.Proofs
open _root_.SSA.Refinement

include he hi hw hl in
theorem MarkProofs.det (h0 : ∀ a w, I.mach.step a w ≠ some ∅) :
    (EqSem.ranked T he hi hw hl).DetSound (EffSem.std he hi hw hl) := by
  intro Γ ξ l L P r t δ δ' vr low nb vt high dt nb' cmp
  have eq := Ref.Guarded.poolR_detSound he hi hw hl h0 vr low nb vt high dt nb'
    (fun γ q mem D env part => (cmp γ q mem D env part).1)
  intro γ q mem D env part
  have rt := eq γ q mem D env part
  have ch := (cmp γ q mem D env part).2
  have det := high .det dt γ q mem D env part
  have s := rt.2.1.conseq (Q' := fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have back := reverse_demands hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (Model.mt_not_blocked h0) (Machine.supp_fst_sub part) s
    det.unfold.seg (Machine.PiSafeRev.ends_exits det fun _ _ _ gen => thrGen_det gen)
    (CValidRegT.not_diverges_cut he hi hw vt mem env part) (Refinement.RunOrder.of_leR rt.2.2.1)
  have front : Demands I.Mt T.sem (fun _ => ∅) D (r.den γ) ((CTm.choice r t).den γ) q.1 := by
    rw [CTm.den_choice]
    exact choose_left hw (Model.mt_equivariant he) T.sem_smul I.flipS rt.1.supports
  exact ⟨rt, rt.1, rt.2.1, demands_trans front ch.forward, back⟩

end SSA.Designated.SC
