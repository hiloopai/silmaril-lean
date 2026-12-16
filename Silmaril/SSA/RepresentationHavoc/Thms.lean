module

public import Silmaril.SSA.RepresentationHavoc.Defs

import Silmaril.Proofs.SSA.RepresentationHavoc.Transport
import Silmaril.Proofs.SSA.RepresentationHavoc.Sequence
import Silmaril.Proofs.SSA.RepresentationHavoc.Laws

/-! New semantic H2 results for Neel Krishnaswami’s λ_lab. See
[the guide](../../../docs/projects/compilers/ssa-representation-havoc.md). -/

public section

namespace SSA.Ref.RepresentationHavoc

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Only the selected exit gains its private footprint. -/
theorem represented_at (L D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (represented L D).at γ x = star (L.at γ x) (D.at γ x) :=
  Proofs.represented_at L D γ x

/-- The ghost witness is trivial. Its predicate is the selected representation. -/
theorem family_sat (D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) (a : I.ty .unit) :
    (family D γ x).sat a = D.at γ x :=
  Proofs.family_sat D γ x a

/-- The gate changes the heap before resuming the same label at the same argument. -/
theorem gate_den (add : Bool) (D : LTyR I Γ l) (t : RTm I Γ k (.lab l)) (γ : I.env Γ)
    (x : I.lab l) :
    (gate add D t).den γ x =
      Tree.bind (if add then I.inhale .unit (family D γ x) else I.exhale .unit (family D γ x))
        (fun _ => t.den γ x) :=
  Proofs.gate_den add D t γ x

/-- The generated stoup denotes the existing exhale–inhale havoc tree. -/
theorem eta_den (D : LTyR I Γ l) (γ : I.env Γ) (x : I.lab l) :
    (eta D).den γ x = Tree.bind (I.havocT (family D γ x)) (fun _ => Tree.ret x) :=
  Proofs.eta_den D γ x

/-- A deterministic framed prefix satisfies both directions of nominal matching. -/
theorem tracks_simulates (hW : NomSepAlg.W1 𝔸 W) {P Q : Set W} {R : I.lab l → Set W}
    {D : LTyR I Γ l} {γ : I.env Γ}
    {s t : I.T (I.lab l)} (tr : Tracks I P Q R (D.at γ) s t) : Simulates P Q D γ s t :=
  Proofs.tracks_simulates hW tr

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
include hE hW

/-- Reinhaling at a public exit establishes the represented postcondition. -/
theorem fill_typ (L D : LTyR I Γ l) : TypLab (represented L D) (gate true D .stoup) L :=
  Proofs.fill_typ hE hW L D

include hI

/-- Exhaling a precise private footprint leaves exactly the public remainder. -/
theorem strip_returns {D : LTyR I Γ l} (prec : Precise D) (γ : I.env Γ) (x : I.lab l)
    {u b v : W} (j : Join u b v) (hb : b ∈ D.at γ x) :
    Returns I ((gate false D .stoup).den γ x) v x u :=
  Proofs.strip_returns hE hI hW prec γ x j hb

/-- The decoded target has the full source observation, including divergence. -/
theorem strip_out {D : LTyR I Γ l} (prec : Precise D) {γ : I.env Γ}
    {s t : I.T (I.lab l)} {u v : W} {K : Finset 𝔸} (ht : Supports (↑K : Set 𝔸) t)
    (nf : ¬ I.M.Faults s u) (m : Matches D γ s t u v) :
    I.M.out (Tree.bind t ((gate false D .stoup).den γ)) v = I.M.out s u :=
  Proofs.strip_out hE hI hW prec ht nf m

/-- Decoded execution satisfies the source postcondition with the original frame. -/
theorem strip_typ {P Q : Set W} {L D : LTyR I Γ l} (prec : Precise D) {γ : I.env Γ}
    {s t : I.T (I.lab l)} {K : Finset 𝔸} (ht : Supports (↑K : Set 𝔸) t)
    (hs : I.M.Triple s P (L.post γ)) (m : Simulates P Q D γ s t) :
    I.M.Triple (Tree.bind t ((gate false D .stoup).den γ)) (star P Q) (L.post γ) :=
  Proofs.strip_typ hE hI hW prec ht hs m

/-- Semantic H2 for regions. Neither raw target equality nor an equation about the
havoced targets is a premise. -/
theorem regionEq {P Q : Assn I Γ} {L D : LTyR I Γ l} {r s t u : RTm I Γ l .reg}
    (prec : Precise D) (eq : EqReg L r s P) (rt : Implements P Q D r t) (su : Implements P Q D s u) :
    EqReg (represented L D) (t.ssubst (eta D)) (u.ssubst (eta D)) (P.star Q) :=
  Proofs.regionEq hE hI hW prec eq rt su

/-- Semantic H2 for labels. Incoming and outgoing layouts may differ. -/
theorem labelEq {M N : LTyR I Γ k} {L D : LTyR I Γ l} {r s t u : RTm I Γ l (.lab k)}
    (prec : Precise D) (eq : EqLab L r s M) (rt : ImplementsLab M N D r t)
    (su : ImplementsLab M N D s u) :
    EqLab (represented L D) (t.ssubst (eta D)) (u.ssubst (eta D)) (represented M N) :=
  Proofs.labelEq hE hI hW prec eq rt su

/-- Discharge the final havoc when the typed continuation absorbs it on every frame. -/
theorem upToUse {L : LTyR I Γ l} {M D : LTyR I Γ k} {r s : RTm I Γ k .reg}
    {P : Assn I Γ} {c : RTm I Γ l (.lab k)}
    (hr : TypReg M r P) (hs : TypReg M s P) (hc : TypLab L c M)
    (ignores : AgreeLab c (.slet c (eta D)) M)
    (eq : EqReg M (r.ssubst (eta D)) (s.ssubst (eta D)) P) :
    EqReg L (r.ssubst c) (s.ssubst c) P :=
  Proofs.upToUse hE hI hW hr hs hc ignores eq

/-- Reduce a unique unrestricted prefix to the continuation at its returned state. -/
theorem returns_bind {c : I.T X} {d : X → I.T Y} {s sd : Finset 𝔸} {u v : W} {x : X}
    (hc : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d) (h : Returns I c u x v) :
    I.M.out (Tree.bind c d) u = I.M.out (d x) v :=
  Proofs.returns_bind hE hI hW hc hd h

/-- Compose two simulations through result-dependent public and private assertions. -/
theorem tracks_bind {P Q : Set W} {R D : X → Set W} {F G : Y → Set W}
    {s t : I.T X} {c d : X → I.T Y} {K : Finset 𝔸}
    (hs : Supports (↑K : Set 𝔸) s) (ht : Supports (↑K : Set 𝔸) t)
    (hc : FunSupports (↑K : Set 𝔸) c) (hd : FunSupports (↑K : Set 𝔸) d)
    (st : Tracks I P Q R D s t) (cd : ∀ x, Tracks I (R x) (D x) F G (c x) (d x)) :
    Tracks I P Q F G (Tree.bind s c) (Tree.bind t d) :=
  Proofs.tracks_bind hE hI hW hs ht hc hd st cd

/-- A deterministic prefix may feed a nondeterministic or divergent continuation. -/
theorem simulates_bind {P Q : Set W} {R F : X → Set W} {D : LTyR I Γ l} {γ : I.env Γ}
    {s t : I.T X} {c d : X → I.T (I.lab l)} {K : Finset 𝔸}
    (hs : Supports (↑K : Set 𝔸) s) (ht : Supports (↑K : Set 𝔸) t)
    (hc : FunSupports (↑K : Set 𝔸) c) (hd : FunSupports (↑K : Set 𝔸) d)
    (st : Tracks I P Q R F s t) (cd : ∀ x, Simulates (R x) (F x) D γ (c x) (d x)) :
    Simulates P Q D γ (Tree.bind s c) (Tree.bind t d) :=
  Proofs.simulates_bind hE hI hW hs ht hc hd st cd

variable (hW2 : NomSepAlg.W2 𝔸 W)
include hW2

/-- At the unrestricted effect every run of the stoup terminates without fault or blocking. -/
theorem eta_total (L D : LTyR I Γ l) (prec : Precise D) :
    ValidLab .tot (represented L D) (eta D) ((represented L D).set Fx.none) :=
  Proofs.eta_total hE hI hW hW2 L D prec

/-- A second reset at a represented exit is observationally redundant. -/
theorem eta_idem (L D : LTyR I Γ l) (prec : Precise D) :
    EqLab (represented L D) ((eta D).ssubst (eta D)) (eta D) (represented L D) :=
  Proofs.eta_idem hE hI hW hW2 L D prec

end SSA.Ref.RepresentationHavoc
