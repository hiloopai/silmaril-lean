module

public import Silmaril.Logic.Isabelle.Logics.ZF.Semantics.Thms
public import Silmaril.Logic.SetTheory.Inductive.ZF

/-! # The pure membership language and native set.mm models -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open SetTheory.Inductive
universe v

/-- Translate every scoped membership formula. No auxiliary symbols are needed. -/
def translate : {k : ℕ} → Formula k → FOL.Formula k
  | _, .bot => .bot
  | _, .eq a b => .eq (.var a) (.var b)
  | _, .mem a b => mem (.var a) (.var b)
  | _, .neg p => (translate p).neg
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .iff p q => (translate p).iff (translate q)
  | _, .conj p q => .conj (translate p) (translate q)
  | _, .disj p q => .disj (translate p) (translate q)
  | _, .all p => .all (translate p)
  | _, .ex p => .ex (translate p)

def judgment {k} (Γ : List (Formula k)) (p : Formula k) : FOL.Seq :=
  ⟨k, Γ.map translate, translate p⟩

/-- Exactly the native model hypotheses used by SetTheory.Inductive.ZF.sound. -/
structure NativeModel where
  carrier : Type v
  [membership : Membership carrier carrier]
  [nonempty : Nonempty carrier]
  zf : ∀ n, SetTheory.ZF carrier (Fin n)

attribute [instance] NativeModel.membership NativeModel.nonempty

/-- A concrete witness of all the native schemes, at a larger carrier universe. -/
noncomputable def standard : NativeModel.{v + 1} where
  carrier := ZFSet.{v}
  zf _ := SetTheory.zf_zfset _

/-- Sequent observations of the canonical expansion of a native model. -/
def nativeValid (N : NativeModel) := FOL.Seq.ValidIn (model (algebra (N.zf 4)))

end Silmaril.Logic.Isabelle.Logics.ZF
