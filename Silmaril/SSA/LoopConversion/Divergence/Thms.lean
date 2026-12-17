module

public import Silmaril.SSA.LoopConversion.Cuts.Thms
public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms
import Silmaril.Proofs.SSA.LoopConversion.Divergence.Backward

/-!
# Divergence with a fixed observer in Neel Krishnaswami's loop square

Independent extension of the finite cuts in `SSA.LoopConversion.Labels`.
See *ssa-v2*, `notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`, and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LoopConversion.Divergence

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

variable {c : CTm T Γ ξ (.prod l m') (.lab m')}

include he hi hw hl

/-- Test autonomous divergence of a prefixed loop beside any fixed good
pool. All finite budgets use the same context. The prefix can change
the part, fork, block or have several outcomes. -/
theorem prefixed_cuts (vh : CValidLab J' h J) (vc : CValidLab (.prod L J') c J')
    (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    let run := fun w => (sys I.Mt T.sem E).Div (D, σ.setThr i w p.1, q)
    let full := Tree.bind (h.den γ x) (Tree.dagger (c.den γ))
    let cut := fun n => Tree.bind (h.den γ x) (Tree.cutOff (c.den γ) (fun _ => ⊥) n)
    run full ↔ ∀ n, run (cut n) :=
  let cuts := Proofs.prefixed_cuts he hi hw hl vh vc had env part ht hk hg
  ⟨cuts.2.2.1, cuts.2.2.2 fin⟩

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include ve vt vu vh

/-- From the converted loop to the original. Internal branching of the
original shadow pools must be finite up to renaming. -/
theorem forward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m))
    (sq : Ordered J (h.ssubst u) (t.ssubst (edge h))) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    (sys I.Mt T.sem E).Div (D, σ.setThr i ((h.ssubst (.fix e u)).den γ x) p.1, q) →
      (sys I.Mt T.sem E).Div (D, σ.setThr i ((CTm.fix e t).den γ x) p.1, q) :=
  (Proofs.stationary he hi hw hl ve vt vu vh quiet had env part ht hk hg).1 fin sq

/-- From the original loop to the converted loop. The extra state on the
right records whether the prefix has run. Neither direction checks which
names the prefix keeps or counts its outcomes. -/
theorem backward (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    (sys I.Mt T.sem E).Div (D, σ.setThr i ((CTm.fix e t).den γ x) p.1, q) →
      (sys I.Mt T.sem E).Div (D, σ.setThr i ((h.ssubst (.fix e u)).den γ x) p.1, q) :=
  (Proofs.stationary he hi hw hl ve vt vu vh quiet had env part ht hk hg).2 fin sq

/-- Transfer divergence at the same observer state after any finite
interaction. Only the order from original to converted is used.
No branching restriction is imposed on the observer. -/
theorem backward_divAt (fin : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')))
    (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) (quiet : SilentAt l J h)
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D)
    {U : Tbl A W T.Fml} {o : Option T.Fml} {q' : E.Q}
    (hs : Start E D U i p.1 o q) (hf : Fits T.sem (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) (E.part q)) :
    DivAt I.Mt T.sem E D (Cfg.one U i ((CTm.fix e t).den γ x) p.1 o) q q' →
      DivAt I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o) q q' :=
  Proofs.backward_divAt he hi hw hl ve vt vu vh fin sq quiet had env hs hf

end SSA.LoopConversion.Divergence
