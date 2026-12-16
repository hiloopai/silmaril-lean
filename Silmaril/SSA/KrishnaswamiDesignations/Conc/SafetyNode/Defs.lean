module

public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Safety.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermNode.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Judge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyNode.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace SafeRel

variable (R : SafeRel T)

/-! ## The clauses (safety.md 1.3) -/

/-- (op), for one action and a specification of it: the specification is sound for the relation.
The tree after the action learns that the result is new, if `fr`. -/
def OpAt {f : S.EOp} (sp : Spec I f) (fr : Prop) : Prop := ∀ {Γ : Ctx S} {l : S.LTy}
  {Post : PostL T l} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
  {γ : I.env Γ} {d : I.ty (S.etrg f) → T.Tr (I.lab l)},
  FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d →
  (∀ x : I.ty (S.etrg f), (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) →
    R.ValidAt Post (supp ((γ, x) : I.env (S.etrg f :: Γ))) (d x)
      (((liftA T (sp.postAt v e)).star F.wk).sat (γ, x))) →
  R.ValidAt Post (supp γ)
    (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) d)
    (((liftA T (sp.preAt v e)).star F).sat γ)

/-- (op): each action has the clause of its specification. -/
def Op (Sg : Specs I) : Prop := ∀ f : S.EOp, R.OpAt (Sg.sp f) (Sg.fresh f)

/-- (observe).  The family is functional, and the interpretation lets an `observe` read it
(plan decision 68), where the precondition holds. -/
def Observe : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {A : S.Ty}
  {P : Assn I (A :: Γ)} {F : CAssn T Γ} (e : Tm S .pure Γ A) {γ : I.env Γ}
  {d : I.ty A → T.Tr (I.lab l)},
  ((((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
  ((((liftA T (P.subst e)).star F).sat γ).Nonempty → I.Observable A (P.fam γ)) →
  FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d →
  (∀ x : I.ty A, R.ValidAt Post (supp ((γ, x) : I.env (A :: Γ))) (d x)
    ((((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)).sat (γ, x))) →
  R.ValidAt Post (supp γ)
    (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) d)
    (((liftA T (P.subst e)).star F).sat γ)

/-- (fork), of the partial mode. -/
def Fork : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {P Q : FmlIn T Γ}
  {F : CAssn T Γ} {φ : Fx} {γ : I.env Γ} {c : T.Tr (I.lab (.arr .unit))}
  {d : 𝔸 → T.Tr (I.lab l)},
  (((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
  R.ValidAt ((LTyR.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ).at γ) (supp γ) c
    ((((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil).sat γ) →
  (∀ a : 𝔸, R.ValidAt Post (supp ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ))) (d a)
    (((handle (.var .z) Q.wk).star F.wk).sat (γ, T.tidN.of a))) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
      (Sum.elim d fun _ => Tree.bind c fun _ => Tree.stopT))
    ((P.assn.star F).sat γ)

/-- (fork↓), of the total mode. -/
def ForkT : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {P Q : FmlIn T Γ}
  {F : CAssn T Γ} {φ : Fx} {γ : I.env Γ} {c : T.Tr (I.lab (.arr .unit))}
  {d : 𝔸 → T.Tr (I.lab l)},
  (((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
  (((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) →
  R.ValidAt ((LTyR.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ).at γ) (supp γ) c
    ((((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil).sat γ) →
  (∀ a : 𝔸, R.ValidAt Post (supp ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ))) (d a)
    (((handle (.var .z) Q.wk).star F.wk).sat (γ, T.tidN.of a))) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
      (Sum.elim d fun _ => Tree.bind c fun _ => Tree.stopT))
    ((P.assn.star F).sat γ)

/-- (join), of the partial mode. -/
def Join : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {Q : FmlIn T Γ} {F : CAssn T Γ}
  {v : Tm S .pure Γ (.base T.tid)} {γ : I.env Γ} {c : T.Tr (I.lab l)},
  R.ValidAt Post (supp γ) c ((Q.assn.star F).sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .join, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    (((handle v Q).star F).sat γ)

/-- (join↓), of the total mode. -/
def JoinT : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {Q : FmlIn T Γ} {F : CAssn T Γ}
  {v : Tm S .pure Γ (.base T.tid)} {m : WithTop ℕ} {O : Finset ℕ} {γ : I.env Γ}
  {c : T.Tr (I.lab l)}, Below Q.lv m O →
  R.ValidAt Post (supp γ) c ((((obsA T Γ m O).star Q.assn).star F).sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .join, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    ((((obsA T Γ m O).star (handle v Q)).star F).sat γ)

/-- (detach) -/
def Detach : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {Q : FmlIn T Γ}
  {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)} {γ : I.env Γ} {c : T.Tr (I.lab l)},
  (∀ pq ∈ T.sem (Q.at γ), pq = emp) →
  R.ValidAt Post (supp γ) c (F.sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .detach, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    (((handle v Q).star F).sat γ)

/-- (newlock) -/
def Newlock (tot : Prop) : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l}
  {Rf : FmlIn T Γ} {F : CAssn T Γ} {γ : I.env Γ} {d : 𝔸 → T.Tr (I.lab l)},
  (((Rf.assn.star F).sat γ).Nonempty → Precise T.sem (Rf.at γ)) →
  (tot → ((Rf.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (Rf.at γ), NoHeld p) →
  (∀ ℓ : 𝔸, R.ValidAt Post (supp ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))) (d ℓ)
    (((lockA 1 one_pos (le_refl 1) (.var .z) Rf.wk).star F.wk).sat (γ, T.lckN.of ℓ))) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .newlock, Rf.at γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) d)
    ((Rf.assn.star F).sat γ)

/-- (acquire) -/
def Acquire (tot : Prop) : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l}
  {Rf : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)} {m : WithTop ℕ}
  {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {γ : I.env Γ} {c : T.Tr (I.lab l)},
  (tot → Below Rf.lv m O) →
  R.ValidAt Post (supp γ) c
    (((((obsA T Γ m (insert Rf.lv O)).star Rf.assn).star (heldA x hx hx' v Rf)).star F).sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    ((((obsA T Γ m O).star (lockA x hx hx' v Rf)).star F).sat γ)

/-- (release) -/
def Release (tot : Prop) : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l}
  {Rf : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)} {m : WithTop ℕ}
  {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {γ : I.env Γ} {c : T.Tr (I.lab l)},
  (tot → ∀ p ∈ T.sem (Rf.at γ), NoHeld p) →
  R.ValidAt Post (supp γ) c
    ((((obsA T Γ m (O.erase Rf.lv)).star (lockA x hx hx' v Rf)).star F).sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .release, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    (((((obsA T Γ m O).star Rf.assn).star (heldA x hx hx' v Rf)).star F).sat γ)

/-- (destroy) -/
def Destroy : Prop := ∀ {Γ : Ctx S} {l : S.LTy} {Post : PostL T l} {Rf : FmlIn T Γ}
  {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)} {γ : I.env Γ} {c : T.Tr (I.lab l)},
  R.ValidAt Post (supp γ) c ((Rf.assn.star F).sat γ) →
  R.ValidAtS Post (supp γ)
    (Tree.node (⟨.inr .destroy, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => c)
    (((lockA 1 one_pos (le_refl 1) v Rf).star F).sat γ)

end SafeRel

/-! ## The interface -/

/-- **A safety relation** for the thread model `T`, the specifications `Sg` and the mode `μ`
(safety.md §1): a relation with the laws and the clause of each node. -/
structure Safety (T : ThrModel I 𝒩) (Sg : Specs I) (μ : Mode) extends SafeRel T where
  knMono : toSafeRel.KnMono
  ret : toSafeRel.Ret
  cons : toSafeRel.Cons
  seq : toSafeRel.Seq
  frame : toSafeRel.Frame
  forget : toSafeRel.Forget
  loop : μ = .part → toSafeRel.Loop
  loopT : μ = .tot → toSafeRel.LoopT
  op : toSafeRel.Op Sg
  observe : toSafeRel.Observe
  fork : μ = .part → toSafeRel.Fork
  forkT : μ = .tot → toSafeRel.ForkT
  join : μ = .part → toSafeRel.Join
  joinT : μ = .tot → toSafeRel.JoinT
  detach : toSafeRel.Detach
  newlock : toSafeRel.Newlock (μ = .tot)
  acquire : toSafeRel.Acquire (μ = .tot)
  release : toSafeRel.Release (μ = .tot)
  destroy : toSafeRel.Destroy

/-- **A moded safety relation** (safety.md 2.2): a safety relation for each mode, and the map
from the total one to the partial one, in the form of validity. -/
structure Safety.Moded (T : ThrModel I 𝒩) (Sg : Specs I) where
  /-- the relation of a mode -/
  rel : (μ : Mode) → Safety T Sg μ
  /-- what is valid in the total mode is valid in the partial mode -/
  forget : ∀ {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)},
    (rel .tot).toSafeRel.ValidAt Post s c A → (rel .part).toSafeRel.ValidAt Post s c A

end Ref

end SSA.Designated
