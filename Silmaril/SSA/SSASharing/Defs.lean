module

public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms

/-!
# Sharing in lexical SSA

New variants of Neel Krishnaswami's translations in *ssa-v2*, `notes/ssa.md`
§§2.8, 4.2 and §5 item 5. The non-case ANF clauses are adapted from his
`lean/SSA/Ord/Strict.lean`. See `NOTICES/KrishnaswamiSSA` for attribution.
-/

@[expose] public section

namespace SSA.Sharing

open SSA.Ord

variable {S : Sig} {Γ K : Ctx S} {A : S.Ty}

/-- The return label of a computation with one exit. -/
def jump : ARgn S (A :: Γ) [A] := .br .z (.var .z)

/-- Bind that exit to one block. The body sees just the new label and the block
sees just the old labels. In particular the block cannot call itself. -/
def join (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) : ARgn S Γ K :=
  .wh [A] (b.lren Ren.appL) fun _ x =>
    match x with
    | .z => r.lren (Ren.appR [A])

/-- ANF with explicit join points. Both arms return through the same label,
even when the continuation itself binds recursive blocks. -/
def bind : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Ren Γ Δ →
    ARgn S (A :: Δ) L → ARgn S Δ L
  | _, _, _, _, _, .var x, ρ, r => .let_ (.var (ρ x)) r
  | _, _, _, _, _, .pop p a, ρ, r => bind a ρ (.pop p (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .eop f a, ρ, r => bind a ρ (.eop f (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .let_ a b, ρ, r => bind a ρ (bind b ρ.lift (r.ren Ren.wk.lift))
  | _, _, _, _, _, .unit, _, r => .let_ .unit r
  | _, _, _, _, _, .pair a b, ρ, r =>
      bind a ρ (bind b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .letpair a b, ρ, r =>
      bind a ρ (.letpair (.var .z)
        (bind b (ρ.comp Ren.wk).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
  | _, _, _, _, _, .inl a, ρ, r => bind a ρ (.let_ (.inl (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .inr a, ρ, r => bind a ρ (.let_ (.inr (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .case a b c, ρ, r =>
      join r (bind a ρ (.case (.var .z)
        (bind b (ρ.comp Ren.wk).lift jump) (bind c (ρ.comp Ren.wk).lift jump)))
  | _, _, _, _, _, .abort a, ρ, r => bind a ρ (.abort (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .iter (A := A) a b, ρ, r =>
      bind a ρ (.wh [A] (.br .z (.var .z)) fun _ x =>
        match x with
        | .z => bind b (ρ.comp Ren.wk).lift
            (.case (.var .z)
              ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A]))
              (.br .z (.var .z))))

/-- Compile in the current value context. -/
abbrev bindId {ε : Eff} (a : Tm S ε Γ A) (r : ARgn S (A :: Γ) K) : ARgn S Γ K :=
  bind a (Ren.id Γ) r

/-- Normalize a lexical region. Each existing where-group keeps its label list
and compiles its body and each of its blocks independently. -/
def normalize : {Γ L : Ctx S} → Rgn S Γ L → ARgn S Γ L
  | _, _, .br ℓ a => bindId a (.br ℓ (.var .z))
  | _, _, .let_ a r => bindId a (normalize r)
  | _, _, .letpair e r => bindId e (.letpair (.var .z) ((normalize r).ren Ren.wk.lift.lift))
  | _, _, .case e r s =>
      bindId e (.case (.var .z) ((normalize r).ren Ren.wk.lift) ((normalize s).ren Ren.wk.lift))
  | _, _, .wh N r W => .wh N (normalize r) fun _ x => normalize (W x)

/-- Krishnaswami's `LTm.D` (`lean/SSA/Trans/Defs.lean`) with a let at each
projection and application. A fix still has one loop body taking the erased
sum of all its entries. The lets prevent copying a tag or argument. -/
def lower : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → Tm S .imp (P.ext Γ) L.erase
  | _, _, _, .stoup => .var .z
  | _, _, _, .fst t => .let_ (.inl (.var .z)) (lower t).wk₁
  | _, _, _, .snd t => .let_ (.inr (.var .z)) (lower t).wk₁
  | _, _, _, .pair t s => .case (.var .z) (lower t).wk₁ (lower s).wk₁
  | _, _, _, .top => .abort (.var .z)
  | Γ, _, _, .lam (A := A) r => lower (Γ := A :: Γ) (P := .reg) r
  | _, _, _, .fix s t => .let_ (.iter (.var .z) (lower t).wk₁) (lower s).wk₁
  | _, _, _, .app t v => .let_ v.up (lower t)
  | _, _, _, .let_ v r => .let_ v.up (lower r)
  | _, _, _, .op f v r => .let_ (.eop f v.up) (lower r)
  | _, _, _, .letpair v r => .letpair v.up (lower r)
  | _, _, _, .case v r₁ r₂ => .case v.up (lower r₁) (lower r₂)
  | _, _, _, .abort v => .abort v.up
  | _, _, P, .slet t u => LTm.sletD P (lower u) (lower t)

/-- Send an erased exit to its lexical label. Even the empty interface is
handled in ANF, using the impossible jump of `Rgn.abort`. -/
def route : {Γ : Ctx S} → (L : S.LTy) → Ren (leaves L) K → ARgn S (L.erase :: Γ) K
  | _, .arr _, κ => .br (κ .z) (.var .z)
  | _, .prod L M, κ =>
      .case (.var .z) (route L ((Ren.appR (leaves M)).comp κ)) (route M (Ren.appL.comp κ))
  | _, .top, _ => .wh [.zero] (.br .z (.var .z)) fun _ x => .br x.appL (.var .z)

/-- A region compiles to a region. A label term compiles to **one** region
with a tag parameter, independent of which leaf will be entered. -/
def back {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) : ARgn S (P.ext Γ) (leaves L) :=
  bindId (lower u) (route L (Ren.id _))

/-! ## Syntax size

Count term constructors and block declarations, including all operands and
bodies. Types are annotations, and a variable or label reference takes
constant space. The interface tree matters because we generate a dispatcher.
-/

/-- Sum over all positions, including distinct positions of the same type. -/
def blockSum : (N : Ctx S) → (∀ ⦃B : S.Ty⦄, Var N B → Nat) → Nat
  | [], _ => 0
  | _ :: N, f => f .z + blockSum N (fun _ x => f (.s x))

/-- Number of expression constructors. -/
def tmSize {Γ : Ctx S} {A : S.Ty} {ε : Eff} : Tm S ε Γ A → Nat
  | .var _ | .unit => 1
  | .pop _ a | .eop _ a | .inl a | .inr a | .abort a => 1 + tmSize a
  | .let_ a b | .pair a b | .letpair a b | .iter a b => 1 + tmSize a + tmSize b
  | .case a b c => 1 + tmSize a + tmSize b + tmSize c

/-- Number of label-calculus constructors including embedded expressions. -/
def labSize {Γ : Ctx S} {L : S.LTy} {P : S.CTy} : LTm S Γ L P → Nat
  | .stoup | .top => 1
  | .fst t | .snd t | .lam t => 1 + labSize t
  | .pair s t | .fix s t | .slet s t => 1 + labSize s + labSize t
  | .app t v => 1 + labSize t + tmSize v
  | .let_ v r | .op _ v r | .letpair v r => 1 + tmSize v + labSize r
  | .case v r s => 1 + tmSize v + labSize r + labSize s
  | .abort v => 1 + tmSize v

/-- Size of the exit interface, counting also empty subtrees. -/
def interfaceSize : S.LTy → Nat
  | .arr _ | .top => 1
  | .prod L M => 1 + interfaceSize L + interfaceSize M

/-- Size of the expanded lexical syntax, counting every declared block once. -/
def rgnSize {Γ K : Ctx S} : Rgn S Γ K → Nat
  | .br _ a => 1 + tmSize a
  | .let_ a r | .letpair a r => 1 + tmSize a + rgnSize r
  | .case a r s => 1 + tmSize a + rgnSize r + rgnSize s
  | .wh N r W => 1 + rgnSize r + blockSum N (fun _ x => 1 + rgnSize (W x))

/-- The exact syntax added by `bind`, independent of the continuation. -/
def bindCost {Γ : Ctx S} {A : S.Ty} {ε : Eff} : Tm S ε Γ A → Nat
  | .var _ | .unit => 2
  | .pop _ a | .eop _ a | .inl a | .inr a | .abort a => 3 + bindCost a
  | .let_ a b => bindCost a + bindCost b
  | .pair a b => 4 + bindCost a + bindCost b
  | .letpair a b => 2 + bindCost a + bindCost b
  | .iter a b => 8 + bindCost a + bindCost b
  | .case a b c => 8 + bindCost a + bindCost b + bindCost c

end SSA.Sharing
