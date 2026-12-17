module

public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Forward

/-!
# A necessary and sufficient separation for Neel Krishnaswami's loop square

Independent extension of the finite cuts in `SSA.LoopConversion.Labels`.
See *ssa-v2*, `notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`, and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LoopConversion.Divergence.Proofs

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

variable {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A} {q : E.Q}
  {σ : Cfg A I.sig W T.Fml (I.lab l)} {i : A} {v : T.Tr (I.lab l)}

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include he hi hw hl ve vt vu vh

theorem feedback_iff (fo : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (fn : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      ¬ Separation J e t u h := by
  have a : Ordered J (h.ssubst u) (t.ssubst (edge h)) :=
    fun γ x p mem D g r => (sq γ x p mem D g r).2.2.2
  have b : Ordered J (t.ssubst (edge h)) (h.ssubst u) :=
    fun γ x p mem D g r => (sq γ x p mem D g r).2.2.1
  constructor
  · rintro eq ⟨γ, x, p, D, E, inst, U, i, o, q, mem, hx, hs, fit, _, obs⟩
    obtain ⟨le, ge⟩ := (eq γ x p mem D hx hs.part).2.2
    have f := le.poolLeR_one E subset_rfl hs (stopOk_empty o) fit
    have g := ge.poolLeR_one E subset_rfl hs (stopOk_empty o) (fits_one_iff.mp fit)
    rcases obs with ⟨s, hd, hn⟩ | hn
    · exact hn (g.le.divAt s hd)
    · exact hn ⟨f.le.infs, g.le.infs⟩
  intro no
  have all : ∀ (γ : I.env Γ) (x : I.lab m) (p : LPart A W T.Fml) (D : Finset A)
      (E : Pool.Env A W T.Fml (I.lab l)) [MulAction (FinPerm A) E.Q]
      (U : Tbl A W T.Fml) (i : A) (o : Option T.Fml) (q : E.Q),
      let old := Cfg.one U i ((CTm.fix e t).den γ x) p.1 o
      let new := Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o
      p ∈ J.at γ x → supp γ ∪ supp x ⊆ D → Start E D U i p.1 o q → Fits T.sem old (E.part q) →
      (∀ s, DivAt I.Mt T.sem E D new q s → DivAt I.Mt T.sem E D old q s) ∧
      (Infs I.Mt T.sem E D old q ↔ Infs I.Mt T.sem E D new q) := by
    intro γ x p D E inst U i o q old new mem hx hs fit
    by_cases live : ∀ n, LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n
    · constructor
      · intro s hd
        by_contra hn
        exact no ⟨γ, x, p, D, E, inst, U, i, o, q, mem, hx, hs, fit, live, .inl ⟨s, hd, hn⟩⟩
      · by_contra hn
        exact no ⟨γ, x, p, D, E, inst, U, i, o, q, mem, hx, hs, fit, live, .inr hn⟩
    push Not at live
    obtain ⟨n, cut⟩ := live
    have marks := marked he hi hw hl ve vt vu vh mem hx hs fit cut
    exact ⟨fun _ => forward_divAt he hi hw hl ve vt vu vh fo a quiet mem hx hs fit cut,
      marks.2 b, marks.1 a⟩
  apply (feedback_iff_infinite he hi hw hl ve vt vu vh sq quiet).mpr
  constructor
  · intro γ x p mem D hx _
    constructor
    · intro E _ V q i U o inc hs _ fit _
      exact backward_divAt he hi hw hl ve vt vu vh fn b quiet mem (hx.trans inc) hs fit
    · intro E _ V q i U o inc hs _ fit
      exact (all γ x p V E U i o q mem (hx.trans inc) hs fit).2.mp
  intro γ x p mem D hx _
  constructor
  · intro E _ V q i U o inc hs _ fit
    exact (all γ x p V E U i o q mem (hx.trans inc) hs (fits_one_iff.mp fit)).1
  · intro E _ V q i U o inc hs _ fit
    exact (all γ x p V E U i o q mem (hx.trans inc) hs (fits_one_iff.mp fit)).2.mpr

theorem feedback_of_leftPost (fo : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (fn : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h)
    (bound : ∀ γ x, ∀ p ∈ J.at γ x, ∀ D, supp γ ∪ supp x ⊆ D → supp p.1 ⊆ D →
      ∃ n, I.Mt.SafeD T.sem leftPost (fun _ => ∅) D (Tree.rounds ((UniformDer.withExit e t).den γ) n x) p.1) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J := by
  apply (feedback_iff he hi hw hl ve vt vu vh fo fn sq quiet).mpr
  rintro ⟨γ, x, p, D, E, _, U, i, o, q, mem, hx, hs, fit, live, _⟩
  obtain ⟨n, ok⟩ := bound γ x p mem D hx hs.part
  have rel : PRel (fun _ _ => True) InlRel
      (Cfg.one U i (Tree.rounds ((UniformDer.withExit e t).den γ) n x) p.1 o)
      (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) :=
    ⟨rfl, rfl, MRel.single i ⟨trivial, rfl⟩, MRel.empty, rfl⟩
  exact no_feedback_of_leftPost ok (rel.fits_iff.mp fit) (live n)

end SSA.LoopConversion.Divergence.Proofs
