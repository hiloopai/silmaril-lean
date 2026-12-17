module

public import Silmaril.SSA.Refinement.UniformSwap.Typed.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Autonomous
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Typed

/-!
# Feedback preserves divergence under finite branching

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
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
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

namespace Proofs

theorem feedback_divAt (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x : I.lab m} {q : LPart A W T.Fml} (hx : q ∈ M.at γ x)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D)
    {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
    {U : Tbl A W T.Fml} {i : A} {o : Option T.Fml} {e e' : E.Q}
    (start : Start E D U i q.1 o e)
    (fits : Fits T.sem (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) (E.part e)) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix s t).den γ x) q.1 o) e e' ↔
      DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix s t')).den γ x) q.1 o) e e' := by
  constructor
  · obtain ⟨τ, map, sp⟩ := pure.exists_map γ
    obtain ⟨H, body⟩ := withExit_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
    obtain ⟨O, hO⟩ := q.2.exists_set
    have inv : (x, q.1) ∈ Machine.namesPost (postD M γ q.2) D :=
      ⟨⟨O, by rw [hO]; exact hx⟩, start.part⟩
    rw [round_loop] at fits
    rw [CTm.den_ssubst_lab, map, Tree.ret_bind, round_loop, round_loop]
    exact LocalDivergence.transfer_divAt H.toPinned (fun a b c d e f => LeRev.toPinned (body a b c d e f).1)
      hf (Finset.subset_union_left.trans dx) (supports_ret_of (Finset.subset_union_right.trans dx))
      inv start fits
  · have rev := (feedback_partial he hi hw hl pure hs ht ht' hh eq γ x q hx D dx start.part).2
    exact rev.shows.divAt E D e i U o (Finset.Subset.refl _) start (stopOk_empty _) (fits_one_iff.mp fits) e'

theorem isolates_iff_marked (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m'))
    {γ : I.env Γ} {x : I.lab m} {q : LPart A W T.Fml} {y : I.lab m'} {a : A}
    (hx : q ∈ M.at γ x) (hy : h.den γ x = Tree.ret y) (ha : a ∉ supp γ ∪ supp y ∪ supp q.1) :
    Pool.UniformSwap.Isolates I.Mt T.sem ((CTm.fix s t).den γ) (supp γ) x q.1 a ↔
      Pool.UniformSwap.Signal.marked.isolates I.Mt T.sem ((CTm.fix s t).den γ) (supp γ) x q.1 a := by
  refine ⟨?_, fun v => ⟨.marked, v⟩⟩
  rintro ⟨_ | _, test⟩
  · obtain ⟨τ, map, sp⟩ := pure.exists_map γ
    have H := typed_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp
    have body := (withExit_square he hi hw hl hs ht ht' hh eq γ q.2 τ map sp).2
    have same : τ x = y := Tree.ret_inj ((map x).symm.trans hy)
    rw [← same] at ha
    rw [show (CTm.fix s t).den γ = Tree.dagger ((withExit s t).den γ) from funext (round_loop γ)] at test
    obtain ⟨O, hO⟩ := q.2.exists_set
    exact (Pool.UniformSwap.Proofs.not_autonomous H (fun a b c d e f => (body a b c d e f).2)
      hf ⟨O, by rw [hO]; exact hx⟩ ha test).elim
  · exact test

theorem feedback_iff_no_marked (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m')) :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔
      ∀ γ x q y a, q ∈ M.at γ x → h.den γ x = Tree.ret y →
        a ∈ supp x → a ∉ supp γ ∪ supp y ∪ supp q.1 →
        ¬ Pool.UniformSwap.Signal.marked.isolates I.Mt T.sem ((CTm.fix s t).den γ) (supp γ) x q.1 a := by
  rw [feedback_iff_no_isolation he hi hw hl pure hs ht ht' hh eq]
  constructor
  · intro ok γ x q y a hx hy ax ha iso
    exact ok ⟨γ, x, q, y, a, hx, hy, ax, ha, .marked, iso⟩
  · rintro ok ⟨γ, x, q, y, a, hx, hy, ax, ha, iso⟩
    exact ok γ x q y a hx hy ax ha
      ((isolates_iff_marked he hi hw hl pure hs ht ht' hh eq hf hx hy ha).mp iso)

end Proofs

end SSA.Designated.Ref.UniformSwap
