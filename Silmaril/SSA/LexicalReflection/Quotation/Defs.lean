module

public import Silmaril.SSA.LexicalReflection.Packing.Thms

/-!
# Quotation of λ_iter into lexical SSA

New construction for Neel Krishnaswami's *ssa-v2*, `notes/ssa.md`
§5 point 3. Expression feedback becomes a singleton recursive where.
-/

@[expose] public section

namespace SSA.LexicalReflection

open Rgn

variable {S : Sig} {Γ L : Ctx S} {A B : S.Ty}

/-- Return a value to the unique exit. -/
def ret (v : Tm S .pure Γ A) : Rgn S Γ [A] := .br .z v

/-- Replace the return label with a parameterized continuation. -/
def bindR (r : Rgn S Γ [A]) (k : Rgn S (A :: Γ) L) : Rgn S Γ L :=
  r.lsubst (single k)

/-- Use the initial result as loop state. Label zero recurs. -/
def loop (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L)) : Rgn S Γ L :=
  .wh [A] (r.lren Ren.appL) (Blocks.one s)

/-- Send a left result to the exit, a right result to the loop. -/
def route (B A : S.Ty) : Rgn S (.sum B A :: Γ) [A, B] :=
  .case (.var (ε := .pure) .z) (.br (.s .z) (.var .z)) (.br .z (.var .z))

/-- Quote a computation. Intermediate values are passed to fresh
parameters in evaluation order. Only effectful instructions need a let. -/
def quote : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Rgn S Γ [A]
  | _, _, _, .var x => ret (.var x)
  | _, _, _, .unit => ret .unit
  | _, _, _, .pop p a => bindR (quote a) (ret (.pop p (.var .z)))
  | _, _, _, .eop f a => bindR (quote a) (.let_ (.eop f (.var .z)) (ret (.var .z)))
  | _, _, _, .let_ a b => bindR (quote a) (quote b)
  | _, _, _, .pair a b =>
      bindR (quote a) (bindR ((quote b).ren Ren.wk) (ret (.pair (.var (.s .z)) (.var .z))))
  | _, _, _, .letpair a b =>
      bindR (quote a) (.letpair (.var (ε := .pure) .z) ((quote b).ren Ren.wk.lift.lift))
  | _, _, _, .inl a => bindR (quote a) (ret (.inl (.var .z)))
  | _, _, _, .inr a => bindR (quote a) (ret (.inr (.var .z)))
  | _, _, _, .case a l r => bindR (quote a)
      (.case (.var (ε := .pure) .z) ((quote l).ren Ren.wk.lift) ((quote r).ren Ren.wk.lift))
  | _, _, _, .abort a => bindR (quote a) (ret (.abort (.var .z)))
  | _, _, _, .iter a b => loop (quote a) (bindR (quote b) (route _ _))

end SSA.LexicalReflection
