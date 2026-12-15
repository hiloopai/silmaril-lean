module

public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Lets.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Sequences of lets (for ssa.md §4)

`Lets S Γ Δ` is a sequence `e` of unary and binary lets that starts in the context `Γ` and
ends in `Δ`; `e.plug q` is the region `e; q`.  `Rgn.wh_plug` is (Dist) for a sequence:
`(e; q) where W ≈ e; (q where W)`.  `Rgn.hoist_block` is the part of (H2) inside the block; the
rest of (H2) is `Rgn.wh_fuse_b`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- A sequence of lets from the context `Γ` to the context `Δ`. -/
inductive Lets (S : Sig) : Ctx S → Ctx S → Type
  | nil {Γ : Ctx S} : Lets S Γ Γ
  | let_ {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} : Tm S ε Γ A → Lets S (A :: Γ) Δ → Lets S Γ Δ
  | letpair {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} :
      Tm S ε Γ (.prod A B) → Lets S (B :: A :: Γ) Δ → Lets S Γ Δ

namespace Lets

variable {Γ Δ : Ctx S} {L N : Ctx S}

/-- `e; q`. -/
def plug : {Γ Δ : Ctx S} → Lets S Γ Δ → Rgn S Δ L → Rgn S Γ L
  | _, _, .nil, q => q
  | _, _, .let_ a e, q => .let_ a (e.plug q)
  | _, _, .letpair a e, q => .letpair a (e.plug q)

/-- The weakening from `Γ` to `Δ`, by the variables that `e` binds. -/
def wkRen : {Γ Δ : Ctx S} → Lets S Γ Δ → Ren Γ Δ
  | _, _, .nil => Ren.id _
  | _, _, .let_ _ e => Ren.wk.comp e.wkRen
  | _, _, .letpair _ e => (Ren.wk.comp Ren.wk).comp e.wkRen

/-- A where-block in the context `Γ`, weakened by the variables that `e` binds. -/
def wkBlocks : {Γ Δ : Ctx S} → Lets S Γ Δ → Blocks S Γ L N → Blocks S Δ L N
  | _, _, .nil, W => W
  | _, _, .let_ _ e, W => e.wkBlocks fun _ x => (W x).ren Ren.wk.lift
  | _, _, .letpair _ e, W => e.wkBlocks fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift

theorem plug_congr : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → {q q' : Rgn S Δ L} → Rgn.Eqv q q' →
    Rgn.Eqv (e.plug q) (e.plug q')
  | _, _, .nil, _, _, h => h
  | _, _, .let_ a e, _, _, h => Rgn.Eqv.let_congr a (plug_congr e h)
  | _, _, .letpair a e, _, _, h => Rgn.Eqv.letpair_congr a (plug_congr e h)

end Lets

/-- The blocks `(ℓ(x) : {t}, W)`. -/
def Rgn.consBlocks {Γ K N : Ctx S} {B : S.Ty} (t : Rgn S (B :: Γ) K)
    (W : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) K) : ∀ ⦃A : S.Ty⦄, Var (B :: N) A → Rgn S (A :: Γ) K
  | _, .z => t
  | _, .s x => W x

end SSA
