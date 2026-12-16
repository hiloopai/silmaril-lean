module

public import Silmaril.SSA.DataImplementation.Logic.Defs

import Silmaril.Proofs.SSA.DataImplementation.Logic

/-! Reindexing of predicates, ghost premises and refined exit records. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)
  {Γ Δ : Ctx S} {A B : S.Ty} {l : S.LTy}

theorem entails {P Q : Assn I Γ} (h : P.Entails Q) : (V.assn P).Entails (V.assn Q) :=
  Proofs.entails V h

include V in
theorem valEq {v w : Tm S .pure Γ A} (h : I.ValEq v w) : J.ValEq (F.value v) (F.value w) :=
  Proofs.valEq V h

theorem conditional {P : Assn I Γ} {v w : Tm S .pure Γ A}
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) :
    ∀ γ, ((V.assn P).sat γ).Nonempty → J.val (F.value v) γ = J.val (F.value w) γ :=
  Proofs.conditional V h

theorem ex (P : Assn I (A :: Γ)) : V.assn P.ex = (V.assn P).ex :=
  Proofs.ex V P

theorem assn_subst (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A) :
    V.assn (P.subst v) = (V.assn P).subst (F.value v) :=
  Proofs.assn_subst V P v

theorem fresh : V.assn (Assn.fresh (Γ := Γ) (A := A)) = .fresh :=
  Proofs.fresh V

theorem fresh₂ : V.assn (Assn.fresh₂ (Γ := Γ) (A := A) (B := B)) = .fresh₂ :=
  Proofs.fresh₂ V

theorem eqTop (v : Tm S .pure Γ A) : V.assn (Assn.eqTop v) = .eqTop (F.value v) :=
  Proofs.eqTop V v

theorem pairTop (v : Tm S .pure Γ (.prod A B)) : V.assn (Assn.pairTop v) = .pairTop (F.value v) :=
  Proofs.pairTop V v

theorem inlTop (v : Tm S .pure Γ (.sum A B)) : V.assn (Assn.inlTop v) = .inlTop (F.value v) :=
  Proofs.inlTop V v

theorem inrTop (v : Tm S .pure Γ (.sum A B)) : V.assn (Assn.inrTop v) = .inrTop (F.value v) :=
  Proofs.inrTop V v

theorem determinate {P : Assn I (A :: Γ)} (h : ∀ γ, (P.fam γ).Determinate) :
    ∀ γ, ((V.assn P).fam γ).Determinate :=
  Proofs.determinate V h

theorem functional {P : Assn I (A :: Γ)} (h : ∀ γ, (P.fam γ).Functional) :
    ∀ γ, ((V.assn P).fam γ).Functional :=
  Proofs.functional V h

theorem noChoice {P : Assn I (A :: B :: Γ)} (h : NoChoice P) : NoChoice (V.assn P) :=
  Proofs.noChoice V h

theorem avail {P : Assn I (A :: Γ)} (h : P.Avail) : (V.assn P).Avail :=
  Proofs.avail V h

theorem room {P : Assn I Γ} {Q : Assn I (A :: Γ)} (h : P.Room Q) :
    (V.assn P).Room (V.assn Q) :=
  Proofs.room V h

theorem subtype {L M : LTyR I Γ l} (h : SubD L M) : SubD (V.label L) (V.label M) :=
  Proofs.subtype V h

theorem label_wk (L : LTyR I Γ l) : V.label (L.wk (A := A)) = (V.label L).wk :=
  Proofs.label_wk V L

theorem label_ex (L : LTyR I (A :: Γ) l) : V.label L.ex = (V.label L).ex :=
  Proofs.label_ex V L

theorem label_subst (L : LTyR I Γ l) (σ : Subst Γ Δ) :
    V.label (L.substS σ) = (V.label L).substS (F.sub σ) :=
  Proofs.label_subst V L σ

theorem label_lower (L : LTyR I (A :: Γ) l) (ρ : I.ty A → I.ty A → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    V.label (L.lower ρ hρ) = (V.label L).lower (fun m n => ρ (V.ty A m) (V.ty A n))
      (fun π m n h => by rw [V.ty_smul, V.ty_smul]; exact hρ π _ _ h) :=
  Proofs.label_lower V L ρ hρ

theorem label_star (L : LTyR I Γ l) (P : Assn I Γ) :
    V.label (L.star P) = (V.label L).star (V.assn P) :=
  Proofs.label_star V L P

theorem label_and (L : LTyR I Γ l) (P : Assn I Γ) :
    V.label (L.and P) = (V.label L).and (V.assn P) :=
  Proofs.label_and V L P

theorem label_meet (L M : LTyR I Γ l) : V.label (L.meet M) = (V.label L).meet (V.label M) :=
  Proofs.label_meet V L M

theorem label_seq (L : LTyR I Γ l) (φ : Fx) : V.label (L.seq φ) = (V.label L).seq φ :=
  Proofs.label_seq V L φ

theorem label_set (L : LTyR I Γ l) (φ : Fx) : V.label (L.set φ) = (V.label L).set φ :=
  Proofs.label_set V L φ

theorem label_mask {L M : LTyR I Γ l} (h : L.set Fx.none = M.set Fx.none) :
    (V.label L).set Fx.none = (V.label M).set Fx.none :=
  Proofs.label_mask V h

theorem availNu {P : Assn I (A :: .base I.loc :: Γ)} (h : P.AvailNu) :
    AvailAt V.loc (V.assn P) :=
  Proofs.availNu V h

include V in
theorem name_surjective (h : Function.Surjective I.ofName) : Function.Surjective J.ofName :=
  Proofs.name_surjective V h

end SSA.Ref.DataImplementation.Values
