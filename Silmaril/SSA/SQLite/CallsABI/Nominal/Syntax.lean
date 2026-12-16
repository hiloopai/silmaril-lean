module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Defs
public import Silmaril.SSA.SQLite.CallsABI.Thms

/-! Intrinsically typed terms using Neel Krishnaswami's λ_iter. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

def argTy (b : Body) : (ts : List Ty) → (∀ t ∈ ts, t ∈ b.types) → _root_.SSA.Ty b.Sort
  | [], _ => .unit
  | t :: ts, h =>
    .prod (.base ⟨t, h t (.head _)⟩) (argTy b ts (fun u hu => h u (.tail _ hu)))

def retTy (b : Body) : (o : Option Ty) → (∀ t ∈ o.toList, t ∈ b.types) → _root_.SSA.Ty b.Sort
  | none, _ => .unit
  | some t, h => .base ⟨t, h t (.head _)⟩

variable {b : Body}

def Sig.src (s : Sig) (wf : s.WF b.types) : _root_.SSA.Ty b.Sort :=
  argTy b s.params (fun t h => (wf t (List.mem_append_left _ h)).1)

def Sig.trg (s : Sig) (wf : s.WF b.types) : _root_.SSA.Ty b.Sort :=
  retTy b s.result (fun t h => (wf t (List.mem_append_right _ h)).1)

theorem Site.wf (s : Site b) : s.decl.sig.WF b.types :=
  (s.allowed.1.2.2.2.2 s.decl s.allowed.2).1

/-- Only the body's sorts and admitted symbols can occur in a term. -/
abbrev iterSig (b : Body) : _root_.SSA.Sig where
  Base := b.Sort
  POp := Empty
  EOp := Site b
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc site := site.decl.sig.src site.wf
  etrg site := site.decl.sig.trg site.wf

/-- Apply the primitive only to operands at its nominal source type. -/
def Site.app (site : Site b) {Γ : _root_.SSA.Ctx (iterSig b)}
    (a : _root_.SSA.Tm (iterSig b) .imp Γ (site.decl.sig.src site.wf)) :
    _root_.SSA.Tm (iterSig b) .imp Γ (site.decl.sig.trg site.wf) :=
  @_root_.SSA.Tm.eop (iterSig b) Γ site a

/-- One tuple of parameters in source order and exactly the declared result. -/
abbrev Body.Term (b : Body) (wf : b.WF) :=
  _root_.SSA.Tm (iterSig b) .imp [b.self.sig.src wf.2.2.2.1] (b.self.sig.trg wf.2.2.2.1)

def eraseType : _root_.SSA.Ty b.Sort → _root_.SSA.Ty CallsABI.Ty
  | .base t => .base t.val.erase
  | .unit => .unit
  | .zero => .zero
  | .prod x y => .prod (eraseType x) (eraseType y)
  | .sum x y => .sum (eraseType x) (eraseType y)

/-- Repackage bits at a *fixed* nominal result type. This is not a
pointer conversion and produces no evidence about the indicated object. -/
def wrapRet : (o : Option Ty) → CallsABI.Result (o.map Ty.erase) → Result o
  | none, _ => ()
  | some _, v => ⟨v⟩

end Silmaril.SSA.SQLite.CallsABI.Nominal
