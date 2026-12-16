module

public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms
import Silmaril.Proofs.SSA.Refinement.RunAction

/-!
# Actions and ghost observations in partial SC triples

Independent proofs of Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §1.5 and `signature-proposal.md`
§1.7 at `2920f0f3`. These clauses use his indexed calculus and
`Pool.ValidRuns` with an empty principal stop post.
-/

public section

namespace SSA.Refinement.RunAction

open Nom Ref RunValidity.Bridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)
include he hw hi hl

/-- Compose a threadwise safe prefix with a continuation valid on pool runs.
At the handoff the result and the returned part are known. No support
condition on the intermediate post is required. -/
theorem bind_at {k l : S.LTy} {Mid : PostL T k} {Post : PostL T l}
    {s : Finset A} {Pre : Set (LPart A W T.Fml)} {c : T.Tr (I.lab k)}
    {d : I.lab k → T.Tr (I.lab l)} (hd : FunSupports (↑s : Set A) d)
    (first : (scPart T).ValidAt Mid s c Pre)
    (next : ∀ x, (livePart T).ValidAt Post (s ∪ supp x) (d x) (Mid x)) :
    (livePart T).ValidAt Post s (Tree.bind c d) Pre :=
  Proofs.bind_at he hw hi hl hd first next

/-- A valid SC action contract gives the action clause on runs,
including its result freshness flag. -/
theorem opAt {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) :
    (livePart T).OpAt sp fr :=
  Proofs.opAt he hw hi hl sp hsp

/-- Discharge the action clause for an entire table. -/
theorem op {Sg : SpecsD16 I} (valid : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    (livePart T).Op Sg :=
  fun f => opAt he hw hi hl (Sg.sp f) (valid f)

/-- An SC action takes and puts no shared resource. The physical frame
stays unchanged, but its assertion may depend on the result `x`. -/
theorem exchange {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr)
    {Γ : Ctx S} {l : S.LTy} {Post : PostL T l}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    {F : CAssnD16 T Γ} {F' : CAssnD16 T (S.etrg f :: Γ)}
    {γ : I.env Γ} {d : I.ty (S.etrg f) → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := A) γ) : Set A) d)
    (keep : ∀ x, F.sat γ ⊆ F'.sat (γ, x))
    (next : ∀ x, (fr → Disjoint (supp (𝔸 := A) x) (supp γ)) →
      (livePart T).ValidAt Post (supp ((γ, x) : I.env (S.etrg f :: Γ))) (d x)
        (((liftAD16 T (sp.postAt v e)).star F').sat (γ, x))) :
    (livePart T).ValidAt Post (supp γ)
      (Tree.bind (Tree.thrF (𝔸 := A) (Fml := T.Fml) (I.act f (I.val v γ))) d)
      (((liftAD16 T (sp.preAt v e)).star F).sat γ) :=
  Proofs.exchange he hw hi hl sp hsp v e hd keep next

/-- For a functional SC observation the continuation need only be valid on runs.
The SC state is fully observable. -/
theorem observe : (livePart T).Observe :=
  Proofs.observe he hw hi hl

end SSA.Refinement.RunAction
