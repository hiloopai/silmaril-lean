module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms

/-! Neel Krishnaswami's withdrawn dead-store premise, *ssa-v2*, proof §1.9.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the source at
`80df7eaef18731316a51ccf036a32b6eb662b033`. This encoding is new. -/

@[expose] public section
namespace SSA.DeadStorePremise
open Nom Ref SSA.Std
noncomputable section

abbrev Context : Ctx sig := [.base .loc]
abbrev Labels : sig.LTy := .prod (.arr .unit) (.arr .unit)
abbrev Bit := Sum PUnit.{1} PUnit.{1}
abbrev first : Bit := .inl .unit
abbrev second : Bit := .inr .unit

def addr : Tm sig .pure Context (.base .loc) := .var .z

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- An initial cell with prescribed contents. The semantic equation also
quantifies over every compatible external frame. -/
def cell (n : ℕ) : Assn (model 𝔸) Context := pt addr (numT n)

/-- Both labels receive unit, own the restored cell and carry the identity effect. -/
def exits : LTyR (model 𝔸) Context Labels :=
  .prod (.arr .unit (cell 𝔸 0).wk Fx.one) (.arr .unit (cell 𝔸 0).wk Fx.one)

/-- The ghost bit owns nothing. Left is always possible. Right requires
the saved read, two binders back, to have been zero. -/
def alternatives : Assn (model 𝔸) (.sum .unit .unit :: .unit :: .base .val :: Context) :=
  ((Assn.eq (.var .z) (.inl .unit)).or (Assn.eq (.var (.s (.s .z))) (numT 0))).and .emp

def choose : RTm (model 𝔸) (.unit :: .base .val :: Context) Labels .reg :=
  .inhale (.sum .unit .unit) (alternatives 𝔸)
    (.case (.var .z) (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit))

def restore : RTm (model 𝔸) (.base .val :: Context) Labels .reg :=
  .op SEOp.write (.pair addr.wk (numT 0)) (choose 𝔸)

/-- The continuation of the proposed dead store. -/
def region : RTm (model 𝔸) Context Labels .reg := .op SEOp.read addr (restore 𝔸)

def havocked : RTm (model 𝔸) Context Labels .reg := RTm.havoc (ptAny addr) (region 𝔸)

def written : RTm (model 𝔸) Context Labels .reg :=
  .op SEOp.write (.pair addr (numT 1)) (region 𝔸).wk

variable {𝔸}

/-- Exact restricted outcomes after the read of v and restoration to w. -/
def results (v : Val 𝔸) (w : Heap 𝔸) : Set (Res 𝔸 (Bit × Heap 𝔸)) :=
  {o | ∃ x : Bit, (x = first ∨ v = .num 0) ∧ o = Res.mk ∅ (x, w)}

end
end SSA.DeadStorePremise
