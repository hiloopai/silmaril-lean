module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Fields

/-! # Actual constructor references and guarded observation syntax -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter
variable {D : TypeModel} {K : Fragment} (M : @Model D K) (b : Focus D 0) {d : Nat} {Γ : Ctx 0 d}

abbrev scheme := Scheme.mk _ (Ty.arrows b.fields (b.law.self b.index b.sizes))

/-- The named symbol may differ from the one used for matching. -/
structure Constructor where
  sym : K.Const (scheme b)
  law : M _ sym = b.law.model _ (b.law.symbol b.index b.sizes b.tag .ctor)

def Constructor.term (z : Constructor M b) : Term K Γ (Ty.arrows b.arg b.self) :=
  Ty.subst_arrows b.fields _ b.args ▸ Term.global ⟨_, z.sym, b.args⟩

abbrev Includes := @Pattern.Includes D _ _ M b.law.model

variable {M} (f : Includes M b)

def tagAt (x : Value D b.self) : Bool :=
  b.law.test b.index b.sizes (b.params Fin.elim0) b.tag (cast (b.self_carrier Fin.elim0) x)

def isTag (x : Term K Γ b.self) : Term K Γ .bool := .app (b.useOp f .test) x

/-- A field is only used in the positive branch. On a miss the result
is the supplied fallback, regardless of the model's chosen field points. -/
def caseAt (L : Sugar.Library M) (x : Term K Γ b.self) (j : b.Slot) {t : Ty 0}
    (yes : Term K Γ (.arr (b.arg j) t)) (no : Term K Γ t) : Term K Γ t :=
  Pattern.branch L.data (isTag b f x) (.app yes (b.get f x j)) no

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
