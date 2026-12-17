module

public import Silmaril.SSA.Refinement.UniformSwap.MarkedCuts.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Typed

/-!
# All five observations of typed feedback

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.poolR T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

namespace Proofs

theorem feedback_of_markedCuts (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    (points : MarkedCuts M s t h) :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M := by
  apply (RunUniformity.feedback_iff_pool he hi hw hl pure hs ht ht' hh eq).mpr
  have old := RunUniformity.forget_square he hi hw hl eq
  apply (feedback_iff_infinite he hi hw hl pure hs ht ht' hh old).mpr
  intro γ x q hx D env _
  constructor
  · intro E act U z i V opt sub st _ fit e yes
    exact (feedback_divAt he hi hw hl pure hs ht ht' hh old hf hx (env.trans sub) st fit).mp yes
  · intro E act U z i V opt sub st _ fit yes
    obtain ⟨τ, map, sp⟩ := pure.exists_map γ
    have H := typed_square he hi hw hl hs ht ht' hh old γ q.2 τ map sp
    obtain ⟨O, hO⟩ := q.2.exists_set
    have entry : (x, q.1) ∈ postD M γ q.2 := ⟨O, by rw [hO]; exact hx⟩
    rw [round_loop] at fit yes
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop]
    exact Pool.UniformSwap.infs_of_checkpoints H (points γ q.2 τ map) (env.trans sub) entry st fit yes

end Proofs

end SSA.Designated.Ref.UniformSwap
