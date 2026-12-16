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

end SSA.Sharing
