module

public import Silmaril.SSA.ImplementationMaps.Validity.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Validity.Locality
import Silmaril.Proofs.SSA.ImplementationMaps.Validity.Attributes
import Silmaril.Proofs.SSA.ImplementationMaps.Validity.Reflection

/-! # Locality, attributes and validity in Neel Krishnaswami's model reduct -/

public section

namespace SSA.Ref.ImplementationMaps

open Nom Machine SepAlg LocalOutcomes Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
  (keep : F.body I.sched.ch.kind = none)

theorem collapse_out {X : Type} [Nominal 𝔸 X] {c : I.T X} {w O}
    (hs : collapse I.M c w = some O) : I.M.out c w = some (some '' O) :=
  Proofs.collapse_out hs

theorem instance_den (K : Logic F) (U : Specs I) {f : S.EOp} {t : Body I f} (hb : F.body f = some t)
    (a : I.ty (S.esrc f)) (b : I.ty (U.sp f).G) :
    (t.subst (argument (F.value (input U f)))).den (((), a), b) = F.code ⟨f, a⟩ :=
  Proofs.instance_den K U hb a b

theorem implementation_local (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (h9 : I9 V) (nb : Nonblocking F U E) (f : S.EOp) (a : I.ty (S.esrc f)) (b : I.ty (U.sp f).G) :
    Local I.M (F.code ⟨f, a⟩) ((contract F keep (U.sp f)).pre a b) :=
  Proofs.implementation_local keep H K m h9 nb f a b

theorem reduct_i9 (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (h9 : I9 V) (nb : Nonblocking F U E) : I9 (theory F keep U) :=
  Proofs.reduct_i9 keep H K m h9 nb

variable (f : S.EOp)

theorem reduct_readOnly : (reduct F keep).ReadOnly f ↔
    ∀ a w, Accepts I.M (F.code ⟨f, a⟩) w → I.M.RoOut (F.code ⟨f, a⟩) w :=
  Proofs.reduct_readOnly keep f

theorem reduct_deterministic : (reduct F keep).Deterministic f ↔
    ∀ a w, Accepts I.M (F.code ⟨f, a⟩) w → I.M.OneOut (F.code ⟨f, a⟩) w :=
  Proofs.reduct_deterministic keep f

theorem typed_readOnly (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : (F.body f).isSome → Covers F keep U f) (hp : E.pred .ro (E.act f (input U f))) :
    (reduct F keep).ReadOnly f :=
  Proofs.typed_readOnly keep f H K m cover hp

theorem typed_deterministic (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : (F.body f).isSome → Covers F keep U f) (hp : E.pred .det (E.act f (input U f))) :
    (reduct F keep).Deterministic f :=
  Proofs.typed_deterministic keep f H K m cover hp

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r t : RTm I Γ l .reg} {P : Assn I Γ}

theorem reverse_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {X : Type} [Nominal 𝔸 X] {e : I.T X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) e) : Preserves (reduct F keep).M I.M (expand F.fullCode e) e :=
  Proofs.reverse_out keep he hi hw hp hs

theorem safe_of_progress (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) (hr : Sequential r) {m a} (ht : ValidReg m (F.label L) (F.term r) (F.assn P) a) :
    Safe F keep r P :=
  Proofs.safe_of_progress keep he hi hw hp hr ht

theorem reflect_equation (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hr : Sequential r) (ht : Sequential t) (sr : Safe F keep r P) (st : Safe F keep t P)
    (eq : EqReg (F.label L) (F.term r) (F.term t) (F.assn P)) :
    EqReg (exits F keep L) (represent F keep r) (represent F keep t) (predicate F keep P) :=
  Proofs.reflect_equation keep he hi hw hr ht sr st eq

theorem reduct_valid (H : Actions G U V) (K : Logic F) (m : ValidModel V) (nb : Nonblocking F U E)
    (images : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P →
      Sequential r ∧ Sequential s ∧ Safe F keep r P ∧ Safe F keep s P ∧
        EqReg (F.label L) (F.term r) (F.term s) (F.assn P)) : ValidModel (theory F keep U) :=
  Proofs.reduct_valid keep H K m nb images

theorem axiom_image (H : Rules G U V) (m : ValidModel V) (ax : U.ax L r t P) :
    EqReg (F.label L) (F.term r) (F.term t) (F.assn P) :=
  Proofs.axiom_image H m ax

theorem rules_model (H : Rules G U V) (m : ValidModel V) (nb : Nonblocking F U E)
    (hp : Progress F)
    (seq : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → Sequential r ∧ Sequential s) :
    ValidModel (theory F keep U) :=
  Proofs.rules_model keep H m nb hp seq

theorem progress_of_specs (H : Actions G U V) (K : Logic F) (m : ValidModel V) (nb : Nonblocking F U E)
    (domain : ∀ f a w, ¬ I.M.Faults (F.code ⟨f, a⟩) w →
      ∃ b h g, h ∈ (contract F keep (U.sp f)).pre a b ∧ Join h g w) :
    Progress F :=
  Proofs.progress_of_specs keep H K m nb domain

end SSA.Ref.ImplementationMaps
