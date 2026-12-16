module

public import Silmaril.SSA.SQLite.CallsABI.Defs
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/-! # The call symbols of Neel Krishnaswami's λ_iter

The signature and syntax use his `SSA.Sig` and `SSA.Tm`. This file supplies
a finite-return interpretation for calls and sequenced summaries.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI

def argTy : List Ty → _root_.SSA.Ty Ty
  | [] => .unit
  | t :: ts => .prod (.base t) (argTy ts)

def retTy : Option Ty → _root_.SSA.Ty Ty
  | none => .unit
  | some t => .base t

/-- Default to effectful even for a local call. -/
abbrev iterSig (env : Env) : _root_.SSA.Sig where
  Base := Ty
  POp := Empty
  EOp := Site env
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc site := argTy site.decl.sig.params
  etrg site := retTy site.decl.sig.result

variable {env : Env} {W E R S : Type}

/-- An effectful primitive application. Arguments are in prototype order. -/
def Site.app (site : Site env) {Γ : _root_.SSA.Ctx (iterSig env)}
    (a : _root_.SSA.Tm (iterSig env) .imp Γ (argTy site.decl.sig.params)) :
    _root_.SSA.Tm (iterSig env) .imp Γ (retTy site.decl.sig.result) :=
  @_root_.SSA.Tm.eop (iterSig env) Γ site a

def Rel.ret (r : R) : Rel W E R :=
  fun w tr v w' => tr = [] ∧ v = r ∧ w' = w

/-- A let-binding threads the *post*-state and appends events in order. -/
def Rel.bind (c : Rel W E R) (k : R → Rel W E S) : Rel W E S :=
  fun w tr r w' => ∃ first mid x last,
    c w first x mid ∧ k x mid last r w' ∧ tr = first ++ last

def Rel.returns (c : Rel W E R) (w : W) : Prop := ∃ tr r w', c w tr r w'

/-- A final-state frame. Intervening reads, volatile accesses and writes
restoring old values must be tracked separately, e.g. as events. -/
def Rel.frames {L B : Type} (c : Rel W E R) (read : W → L → B) (writes : L → Prop) : Prop :=
  ∀ w tr r w', c w tr r w' → ∀ l, ¬ writes l → read w' l = read w l

/-- A finite deterministic summary may reject inputs. -/
abbrev Summary (s : Sig) (W E : Type) := s.Args → W → Option (List E × s.Ret × W)

def Contract.ofSummary {s : Sig} (f : Summary s W E) : Contract s W E where
  pre a w := (f a w).isSome
  post a w tr r w' := f a w = some (tr, r, w')

/-- Instantiation of a summary under a continuation. Rejection has no
returning execution. The original prefix and state changes survive. -/
def inlineSummary {s : Sig} (f : Summary s W E) (a : s.Args) (k : s.Ret → Rel W E R) :
    Rel W E R := fun w tr r w' =>
  match f a w with
  | none => False
  | some (first, x, mid) => ∃ last, k x mid last r w' ∧ tr = first ++ last

/-- The default SQLite callback forwards the base address of the first
member and ignores only the helper's integer result. -/
def pthreadMutexEnter (m : Model W E) (p : BitVec 64) : Rel W E Unit :=
  (lockSite.call m (p, ())).bind fun _ => .ret ()

end Silmaril.SSA.SQLite.CallsABI
