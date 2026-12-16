module

public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/-!
# Literal lexical SSA round trips

Neel Krishnaswami, `ssa-v2`, `notes/ssa.md` §2.8, remark after (B3).
See `NOTICES/KrishnaswamiSSA`. This fragment and the comparison of
syntax trees are new. Both translations are Krishnaswami's.
-/

@[expose] public section

namespace SSA.Sharing.Verbatim

variable {S : Sig} {Γ L : Ctx S}

/-- The original (B3) composite, identifying positions in the two exit lists. -/
def round (r : Rgn S Γ L) : Rgn S Γ L := r.tr.backRgn.lren (Ren.ofLty L)

/-- The part of the atomic grammar on which (B3) holds as syntax equality.
Use the least effect for each instruction. Branch arguments can be any
pure term. Variable and unit bindings, abort and recursive groups are omitted. -/
inductive Kept : {Γ : Ctx S} → Rgn S Γ L → Prop
  | br {Γ : Ctx S} {A : S.Ty} (ℓ : Var L A) (v : Tm S .pure Γ A) : Kept (.br ℓ v)
  | pop {Γ : Ctx S} (p : S.POp) (x : Var Γ (S.psrc p)) {r : Rgn S (S.ptrg p :: Γ) L} :
      Kept r → Kept (.let_ (ε := .pure) (.pop p (.var x)) r)
  | eop {Γ : Ctx S} (f : S.EOp) (x : Var Γ (S.esrc f)) {r : Rgn S (S.etrg f :: Γ) L} :
      Kept r → Kept (.let_ (.eop f (.var x)) r)
  | pair {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) (y : Var Γ B) {r : Rgn S (.prod A B :: Γ) L} :
      Kept r → Kept (.let_ (ε := .pure) (.pair (.var x) (.var y)) r)
  | inl {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) {r : Rgn S (.sum A B :: Γ) L} :
      Kept r → Kept (.let_ (ε := .pure) (.inl (.var x)) r)
  | inr {Γ : Ctx S} {A B : S.Ty} (y : Var Γ B) {r : Rgn S (.sum A B :: Γ) L} :
      Kept r → Kept (.let_ (ε := .pure) (.inr (.var y)) r)
  | letpair {Γ : Ctx S} {A B : S.Ty} (x : Var Γ (.prod A B)) {r : Rgn S (B :: A :: Γ) L} :
      Kept r → Kept (.letpair (ε := .pure) (.var x) r)
  | case {Γ : Ctx S} {A B : S.Ty} (x : Var Γ (.sum A B))
      {r : Rgn S (A :: Γ) L} {s : Rgn S (B :: Γ) L} :
      Kept r → Kept s → Kept (.case (ε := .pure) (.var x) r s)

/-- Bind the unit atom and pass the result to a single exit. -/
def bindUnit (S : Sig) : Rgn S [] [.unit] :=
  .let_ (ε := .pure) .unit (.br .z (.var .z))

end SSA.Sharing.Verbatim
