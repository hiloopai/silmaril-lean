module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderGen.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Effect rules for sequencing, base actions, hiding, locks and forks. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- Sequence unit effects. Only the determinacy case calls for `DetSeq`. -/
theorem _root_.SSA.Designated.SC.unitR_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {π : Pred}
    (hDS : π = .det → DetSeq T) {Z Y : Type} [Nominal 𝔸 Z] [Nominal 𝔸 Y] {D sd : Finset 𝔸}
    {c : T.Tr Z} {d : Z → T.Tr Y} {p : Part 𝔸 W T.Fml}
    {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W T.Fml)}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hp : supp p ⊆ D)
    (hc : _root_.SSA.Pool.ValidRuns I.Mt T.sem Mid (fun _ => ∅) D c p)
    (hu : _root_.SSA.Pool.UnitR I.Mt T.sem π D c p)
    (hk : ∀ D' z r, D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret z : T.Tr Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → _root_.SSA.Pool.UnitR I.Mt T.sem π D' (d z) r)
    (hv : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    _root_.SSA.Pool.UnitR I.Mt T.sem π D (Tree.bind c d) p :=
  _root_.SSA.Designated.SC.proof_eg_unitR_bind hE hI hW1 hL hDS hd hsd hp hc hu hk hv

section At

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D : Finset 𝔸}
  {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.EffAtR.bindS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : π = .det → DetSeq T)
    {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtR π M D c q)
    (hR : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postP (M.at γ) q.2) (fun _ => ∅) D c q.1)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtR π L D' (d x) q') :
    EffAtR π L D (Tree.bind c d) q :=
  _root_.SSA.Designated.SC.EffAtR.proof_eg_bindS hE hI hW1 hL hDS hd hD hq hc hR hk

end At

section Slet

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLabR.sletS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T)
    {M : LTyR T.parts Γ k}
    {K : LTyR T.parts Γ k'} {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab k')}
    (ht : CEffLabR L t M) (hs : CEffLabR M s K) (hR : (scRuns T).ValidLab M s K) :
    CEffLabR L (.slet t s) K :=
  _root_.SSA.Designated.SC.CEffLabR.proof_eg_sletS hE hI hW1 hL hDS ht hs hR

theorem _root_.SSA.Designated.SC.CEffRegR.sletS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T)
    {M : LTyR T.parts Γ k}
    {P : CAssn T Γ} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {r : CTm T Γ ξ k .reg}
    (ht : CEffLabR L t M) (hr : CEffRegR M r P δ) (hR : (scRuns T).ValidReg M r P) :
    CEffRegR L (.slet t r) P δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_sletS hE hI hW1 hL hDS ht hr hR

end Slet

section Step

variable {l : S.LTy} {L : LTyR T.parts Γ l}

theorem effR_stepK (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {π : Pred}
    (hDS : π = .det → DetSeq T)
    {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c)
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach) c)
    {Pre : Set W} {Qs : Set (X × W)} (hT : I.M.Triple c Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → EffAtR π L D (d x) q)
    {h : W} (hh : h ∈ Pre) {D : Finset 𝔸} (hΨ : (EffSem.std hE hI hW1 hL).Ψ π X D c h)
    {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    EffAtR π L D (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) c) fun x => d (j x)) q :=
  proof_eg_effR_stepK hE hW1 hI hL hnb hDS γ j hj hc hA hT hQs hlink hds hr hh hΨ hf hjq hD hqD

end Step

section Act

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hDS : DetSeq T)

include hnb hDS

theorem _root_.SSA.Designated.SC.CEffRegR.op {f : S.EOp} (sp : Spec I.toInterpretation f)
    {fr : Prop}
    (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffRegR L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk) δ) :
    CEffRegR L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_op hE hW1 hI hL hnb hDS sp hsp v e hgen hr

theorem _root_.SSA.Designated.SC.CEffRegR.opFresh {f : S.EOp}
    (sp : Spec I.toInterpretation f)
    (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), ∀ h ∈ sp.pre (I.val v.lg γ) (I.val e γ),
      ∀ D : Finset 𝔸, supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty (S.etrg f)) D (I.act f (I.val v.lg γ)) h)
    (hr : CEffRegR L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh) δ) :
    CEffRegR L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_opFresh hE hW1 hI hL hnb hDS sp hsp v e hgen hr

theorem _root_.SSA.Designated.SC.CEffRegR.observe {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    {g δ : Fx}
    (hgen : ∀ π, g.has π → ∀ (γ : I.env Γ), (((liftA T (P.subst e)).star F).sat γ).Nonempty →
      ∀ h ∈ (P.subst e).sat γ, ∀ D : Finset 𝔸,
      supp γ ⊆ D → supp h ⊆ D →
        (EffSem.std hE hI hW1 hL).Ψ π (I.ty A) D (I.observe A (P.fam γ)) h)
    (hr : CEffRegR L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) δ) :
    CEffRegR L (.observe A P r) ((liftA T (P.subst e)).star F) (g.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_observe hE hW1 hI hL hnb hDS e hfun hgen hr

end Act

section Ex

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}

theorem supports_postX (L : LTyR T.parts Γ l) (π : Pred) (s : Set 𝔸) :
    Supports s (postX L π) :=
  proof_eg_supports_postX L π s

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem _root_.SSA.Designated.SC.EffAtR.forget {π : Pred} {D s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (hc : Supports (↑D : Set 𝔸) c) (hq : supp q.1 ⊆ D)
    (h : EffAtR π L (D ∪ s) c q) : EffAtR π L D c q :=
  _root_.SSA.Designated.SC.EffAtR.proof_eg_forget hE hW1 hc hq h

theorem _root_.SSA.Designated.SC.CEffRegR.ex {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffRegR L.wk r.wkG P δ) : CEffRegR L r P.ex δ :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_ex hE hW1 h

theorem _root_.SSA.Designated.SC.CEffLabR.ex {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLabR L.wk t.wkG M) : CEffLabR L t M.ex :=
  _root_.SSA.Designated.SC.CEffLabR.proof_eg_ex hE hW1 h

end Ex

section Thread

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem effAtR_thrNode {k : ThrKind.{0}} {v : ThrKind.ArgF 𝔸 T.Fml k}
    (hk : k ≠ .fork) (hk' : k ≠ .stop) (hj : k ≠ .join) (ha : k ≠ .acquire)
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ → T.Tr (I.lab l)} {D sd : Finset 𝔸}
    {q : LPart 𝔸 W T.Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hs : I.Mt.SafeDRev T.sem (fun D' => {y | EffAtR .nb L D' (κ y.1) (y.2, q.2)}) (fun _ => ∅) D
      (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1) :
    EffAtR .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q :=
  proof_eg_effAtR_thrNode hE hI hW1 hL hk hk' hj ha hκ hsd hs

theorem _root_.SSA.Designated.SC.CEffRegR.detach {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffRegR L r F δ) :
    CEffRegR L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_detach hE hI hW1 hL he hr

theorem _root_.SSA.Designated.SC.CEffRegR.newlock {R : FmlIn T Γ} {F : CAssn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffRegR L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffRegR L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_newlock hE hI hW1 hL hR hr

theorem _root_.SSA.Designated.SC.CEffRegR.destroy {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (hr : CEffRegR L r (R.assn.star F) δ) :
    CEffRegR L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_destroy hE hI hW1 hL hr

theorem _root_.SSA.Designated.SC.CEffRegR.release {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffRegR L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F) δ) :
    CEffRegR L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v.lg R)).star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_release hE hI hW1 hL hr

/-- Krishnaswami’s original proof at `d3fc7e26`, before generalizing the child exit post. -/
theorem _root_.SSA.Designated.SC.CEffRegR.fork_d3fc {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_fork_d3fc hE hI hW1 hL hP hc hcR hr

/-- The child's post at each observation must entail the promised resource assertion. -/
theorem _root_.SSA.Designated.SC.CEffRegR.forkOf {P Q : FmlIn T Γ} {F : CAssn T Γ} {δc δ : Fx}
    {Lc : LTyR T.parts Γ (.arr .unit)}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hLc : ∀ (γ : I.env Γ) (x : I.lab (.arr .unit)) (p' : Part 𝔸 W T.Fml) (o : Obs),
      (x, p') ∈ postP (Lc.at γ) o → p' ∈ T.sem (Q.at γ))
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR Lc c (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg Lc c (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_forkOf hE hI hW1 hL hLc hP hc hcR hr

theorem _root_.SSA.Designated.SC.CEffRegR.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_fork hE hI hW1 hL hP hc hcR hr

/-- Fork with an explicit child observation post, as used by the total fork rule. -/
theorem _root_.SSA.Designated.SC.CEffRegR.forkObs {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegR (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hcR : (scRuns T).ValidReg (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEffRegR L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegR L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffRegR.proof_eg_forkObs hE hI hW1 hL hP hc hcR hr

end Thread

end Ref

end SSA.Designated

namespace SSA.SC
export _root_.SSA.Designated.SC (DetSeq unitR_bind)
end SSA.SC

namespace SSA.SC.EffAtR
export _root_.SSA.Designated.SC.EffAtR (bindS forget)
end SSA.SC.EffAtR

namespace SSA.SC.CEffLabR
export _root_.SSA.Designated.SC.CEffLabR (sletS ex)
end SSA.SC.CEffLabR

namespace SSA.SC.CEffRegR
export _root_.SSA.Designated.SC.CEffRegR (sletS op opFresh observe ex detach newlock destroy release
  fork_d3fc forkOf fork forkObs)
end SSA.SC.CEffRegR

namespace SSA.Ref
export _root_.SSA.Designated.Ref (effR_stepK supports_postX effAtR_thrNode)
end SSA.Ref
