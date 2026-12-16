module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Thms

/-! Structural, type-preserving erasure in Neel Krishnaswami's λ_iter.
The interpreter for the resulting call fragment remains partial. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal

variable {b : Body}

def eraseVar {Γ : _root_.SSA.Ctx (iterSig b)} {A : (iterSig b).Ty} :
    _root_.SSA.Var Γ A →
      _root_.SSA.Var (S := CallsABI.iterSig b.eraseEnv) (Γ.map eraseType) (eraseType A)
  | .z => .z
  | .s x => .s (eraseVar x)

/-- Erase every binder at the same position. The effect index is unchanged. -/
def eraseTm {Γ : _root_.SSA.Ctx (iterSig b)} {A : (iterSig b).Ty} {ε : _root_.SSA.Eff} :
    _root_.SSA.Tm (iterSig b) ε Γ A →
      _root_.SSA.Tm (CallsABI.iterSig b.eraseEnv) ε (Γ.map eraseType) (eraseType A)
  | .var v => .var (eraseVar v)
  | .pop empty _ => Empty.elim empty
  | .eop site a => by
    let s : Site b := site
    have x := eraseTm a
    rw [show eraseType ((iterSig b).esrc site) = _ from erase_src s.decl.sig s.wf] at x
    rw [show eraseType ((iterSig b).etrg site) = _ from erase_trg s.decl.sig s.wf]
    exact s.erase.app x
  | .let_ a c => .let_ (eraseTm a) (eraseTm c)
  | .unit => .unit
  | .pair a c => .pair (eraseTm a) (eraseTm c)
  | .letpair a c => .letpair (eraseTm a) (eraseTm c)
  | .inl a => .inl (eraseTm a)
  | .inr a => .inr (eraseTm a)
  | .case a l r => .case (eraseTm a) (eraseTm l) (eraseTm r)
  | .abort a => .abort (eraseTm a)
  | .iter a c => .iter (eraseTm a) (eraseTm c)

def Body.eraseTerm {wf : b.WF} (term : b.Term wf) :
    _root_.SSA.Tm (CallsABI.iterSig b.eraseEnv) .imp
      [CallsABI.argTy b.self.sig.erase.params] (CallsABI.retTy b.self.sig.erase.result) := by
  rw [← erase_src b.self.sig wf.2.2.2.1, ← erase_trg b.self.sig wf.2.2.2.1]
  exact eraseTm term

end Silmaril.SSA.SQLite.CallsABI.Nominal
