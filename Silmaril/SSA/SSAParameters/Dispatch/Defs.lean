module

public import Silmaril.SSA.IndexedKrishnaswami.Regions
public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Thms

/-! A finite family of continuations as data in Krishnaswami's first-order SSA. -/

@[expose] public section

namespace SSA.Parameters

variable {S : Sig} {Γ L K : Ctx S} {n : Nat} {A : S.Ty} {ε : Eff}

/-- Each static target accepts its own environment paired with a common argument. -/
structure Table (S : Sig) (L : Ctx S) (A : S.Ty) (n : Nat) where
  env : Fin n → S.Ty
  target : (i : Fin n) → Var L (.prod (env i) A)

namespace Table

variable (c : Table S L A n)

def rename (κ : Ren L K) : Table S K A n := ⟨c.env, fun i => κ (c.target i)⟩

/-- Indexed coproduct of environment types. Its tag identifies the code. -/
abbrev code : S.Ty := Indexed.sum.fold c.env

def pack (i : Fin n) (v : Tm S ε Γ (c.env i)) : Tm S ε Γ c.code :=
  Indexed.Iter.inj c.env i v

def invoke (f : Tm S ε Γ c.code) (a : Tm S .pure Γ A) : Rgn S Γ L :=
  Indexed.Lex.cases c.env f fun i => .br (c.target i) (.pair (.var .z) a.wk)

/-- Send a saved continuation to a receiver, which applies *its parameter*. -/
def pass (f : Tm S .pure Γ c.code) (a : Tm S .pure Γ A) : Rgn S Γ L :=
  .wh [c.code] (.br .z f) (Rgn.Blocks.one ((c.invoke (.var (ε := .pure) .z) a.wk).lren Ren.wk))

def packVal (i : Fin n) (v : Ord.Val S Γ (c.env i)) : Ord.Val S Γ c.code :=
  Indexed.Ord.inj c.env i v

def invokeVal (f : Ord.Val S Γ c.code) (a : Ord.Val S Γ A) : Ord.Tmr S Γ L :=
  Indexed.Ord.cases c.env f fun i => .br (c.target i) (.pair (.var .z) (a.ren Ren.wk))

end Table

end SSA.Parameters
