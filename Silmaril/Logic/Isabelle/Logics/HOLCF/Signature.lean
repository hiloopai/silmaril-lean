module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms
public import Silmaril.Logic.Isabelle.Logics.HOLCF.Domain

@[expose] public section

/-! # A monomorphic HOLCF instance and typed object quotations -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open Institution.Metatheory (HolSig)
open HOLLight

universe u

namespace Syntax

abbrev D := Ty.app 0 []
abbrev C := Ty.app 1 []
abbrev mapSeq := Ty.arr .ind C
abbrev seq := Ty.arr .ind D
abbrev endo := Ty.arr D D
abbrev pred := Ty.arr D .bool
abbrev ipred := Ty.arr .ind .bool

/-- All symbols are monomorphic. The order is also the field order of `Operations`. -/
def declarations : List Ty :=
  [.ind, .arr .ind .ind, .arr D pred, D, .arr seq D, .arr endo .bool, .arr pred .bool,
    .arr C endo, .arr endo C, .arr C (.arr D seq), .arr C D]

end Syntax

open Syntax

/-- The two nullary operators name a pointed cpo and its continuous endomaps. -/
def signature : HolSig := ⟨⟨[0, 0], declarations.map (Scheme.mk 0)⟩⟩

theorem signature_valid : signature.sig.Valid := by
  simp [Signature.Valid, Scheme.WellFormed, signature, declarations, seq, pred, endo, C, D,
    Ty.WellFormed, Ty.Scoped]

def Model.domain (M : HOLLight.Model.{u} signature.sig) : Carrier.{u} := M.typeOp 0 []
def Model.cfun (M : HOLLight.Model.{u} signature.sig) : Carrier.{u} := M.typeOp 1 []

/-- Read the chosen instance without quantifying over a type or term environment. -/
def read (M : HOLLight.Model.{u} signature.sig) :
    Operations Carrier.ind.{u} (Model.domain M) (Model.cfun M) where
  zero := M.constant 0 ⟨0, .ind⟩ rfl []
  suc := M.constant 1 ⟨0, .arr .ind .ind⟩ rfl []
  below := M.constant 2 ⟨0, .arr D pred⟩ rfl []
  bottom := M.constant 3 ⟨0, D⟩ rfl []
  lub := M.constant 4 ⟨0, .arr seq D⟩ rfl []
  cont := M.constant 5 ⟨0, .arr endo .bool⟩ rfl []
  adm := M.constant 6 ⟨0, .arr pred .bool⟩ rfl []
  rep := M.constant 7 ⟨0, .arr C endo⟩ rfl []
  abs := M.constant 8 ⟨0, .arr endo C⟩ rfl []
  iterate := M.constant 9 ⟨0, .arr C (.arr D seq)⟩ rfl []
  fix := M.constant 10 ⟨0, .arr C D⟩ rfl []

namespace Syntax

open HOLLight.Shallow

variable {Γ : List Ty}

theorem wfD : D.WellFormed signature.sig.tyOps := ⟨rfl, trivial⟩
theorem wfC : C.WellFormed signature.sig.tyOps := ⟨rfl, trivial⟩
theorem wfI : Ty.ind.WellFormed signature.sig.tyOps := trivial
theorem wfMaps : mapSeq.WellFormed signature.sig.tyOps := ⟨wfI, wfC⟩
theorem wfSeq : seq.WellFormed signature.sig.tyOps := ⟨wfI, wfD⟩
theorem wfEndo : endo.WellFormed signature.sig.tyOps := ⟨wfD, wfD⟩
theorem wfPred : pred.WellFormed signature.sig.tyOps := ⟨wfD, trivial⟩
theorem wfIPred : ipred.WellFormed signature.sig.tyOps := ⟨wfI, trivial⟩

def symbol (n : Nat) (A : Ty) (h : signature.sig.consts[n]? = some ⟨0, A⟩)
    (wf : A.WellFormed signature.sig.tyOps) (sc : A.Scoped 0) :=
  Quote.user.{u} (Γ := Γ) h ⟨wf, sc⟩ [] rfl (by simp)

def zero : Quote.{u} signature.sig Γ .ind (fun M _ _ _ => (read M).zero) :=
  symbol 0 .ind rfl wfI (by repeat' constructor)

def suc : Quote.{u} signature.sig Γ (.arr .ind .ind) (fun M _ _ _ => (read M).suc) :=
  symbol 1 (.arr .ind .ind) rfl ⟨wfI, wfI⟩ (by repeat' constructor)

def below : Quote.{u} signature.sig Γ (.arr D pred) (fun M _ _ _ => (read M).below) :=
  symbol 2 (.arr D pred) rfl ⟨wfD, wfPred⟩ (by repeat' constructor)

def bottom : Quote.{u} signature.sig Γ D (fun M _ _ _ => (read M).bottom) :=
  symbol 3 D rfl wfD (by repeat' constructor)

def lub : Quote.{u} signature.sig Γ (.arr seq D) (fun M _ _ _ => (read M).lub) :=
  symbol 4 (.arr seq D) rfl ⟨wfSeq, wfD⟩ (by repeat' constructor)

def cont : Quote.{u} signature.sig Γ (.arr endo .bool) (fun M _ _ _ => (read M).cont) :=
  symbol 5 (.arr endo .bool) rfl ⟨wfEndo, trivial⟩ (by repeat' constructor)

def adm : Quote.{u} signature.sig Γ (.arr pred .bool) (fun M _ _ _ => (read M).adm) :=
  symbol 6 (.arr pred .bool) rfl ⟨wfPred, trivial⟩ (by repeat' constructor)

def rep : Quote.{u} signature.sig Γ (.arr C endo) (fun M _ _ _ => (read M).rep) :=
  symbol 7 (.arr C endo) rfl ⟨wfC, wfEndo⟩ (by repeat' constructor)

def abs : Quote.{u} signature.sig Γ (.arr endo C) (fun M _ _ _ => (read M).abs) :=
  symbol 8 (.arr endo C) rfl ⟨wfEndo, wfC⟩ (by repeat' constructor)

def iterate : Quote.{u} signature.sig Γ (.arr C (.arr D seq)) (fun M _ _ _ => (read M).iterate) :=
  symbol 9 (.arr C (.arr D seq)) rfl ⟨wfC, wfD, wfSeq⟩ (by repeat' constructor)

def fix : Quote.{u} signature.sig Γ (.arr C D) (fun M _ _ _ => (read M).fix) :=
  symbol 10 (.arr C D) rfl ⟨wfC, wfD⟩ (by repeat' constructor)

end Syntax
end Silmaril.Logic.Isabelle.Logics.HOLCF
