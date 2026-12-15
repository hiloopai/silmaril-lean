module

public import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Strict.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Making a region strict (ssa.md §1.4, §4.2, (R2))

* `ARgn S Γ L` is the set of ANF regions ([SSA] Figure 24, ssa.md §1.4): a region that binds only
  atomic expressions and branches and cases only on values.  `ARgn.rgn` forgets this.
* `SRgn S Γ L` is the set of strict regions ([SSA] Figure 25, ssa.md §1.4):

      β ::= τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ | let x = a; β | let (x, y) = a; β

  with `τ` a terminator `Tmr` of ordinary SSA and `a` a value or an instruction applied to a
  value, as in the blocks `Blk` of ordinary SSA.  `SRgn.rgn` is the region.  It is built from
  `Tmr.rgn` and from the same lets as `Blk.lets`, so that a strict region has the shape of
  `Iface.Der.reg`.
* `ANFren`, `ANFlet` and `Rgn.ANF` are the functions `ANFlet` and `ANF` of ssa.md §4.2 ([SSA]
  equations 19 and 20); `SRgn.whS` and `ARgn.ssa` are `SSAa` and `SSA` ([SSA] equation 28);
  `Rgn.strict` is `strict`.
* `Rgn.strict_eqv` is (R2): `strict(r) ≈ r`.  That `strict(r)` is a strict region with the typing
  of `r` is the type of `Rgn.strict`.

The steps of the proof of (R2) in ssa.md are `ANFlet_eqv` (a), `Rgn.ANF_eqv` (b),
`SRgn.whS_eqv` and `ARgn.ssa_eqv` (c).

Differences from ssa.md §4.2 are listed at the definitions.  The main ones: the expressions of
`Rgn` are all the terms of λ_iter, so `ANFlet` has a clause for `iter`, which becomes a
where-block; and `SSA` does not apply `ANF` again to the blocks it meets, so that it is
structurally recursive.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Ord

/-! ## ANF regions -/

/-- ANF regions ([SSA] Figure 24, ssa.md §1.4): `ARgn S Γ L` is `Γ ⊢ r ▷ L` for a region `r` that
binds only atomic expressions and branches and cases only on values.

The atomic expressions are the values of ssa.md §3.1 (which include the variables, the unit, and
the pairs and injections of variables), an instruction applied to a value, and abort of a
value. -/
inductive ARgn (S : Sig) : Ctx S → Ctx S → Type
  /-- `br ℓ v` -/
  | br {Γ L : Ctx S} {A : S.Ty} : Var L A → Val S Γ A → ARgn S Γ L
  /-- `let x = v; r` -/
  | let_ {Γ L : Ctx S} {A : S.Ty} : Val S Γ A → ARgn S (A :: Γ) L → ARgn S Γ L
  /-- `let x = p v; r`, for a pure instruction `p` -/
  | pop {Γ L : Ctx S} (p : S.POp) :
      Val S Γ (S.psrc p) → ARgn S (S.ptrg p :: Γ) L → ARgn S Γ L
  /-- `let x = f v; r`, for an effectful instruction `f` -/
  | eop {Γ L : Ctx S} (f : S.EOp) :
      Val S Γ (S.esrc f) → ARgn S (S.etrg f :: Γ) L → ARgn S Γ L
  /-- `let x = abort v; r` -/
  | abort {Γ L : Ctx S} {A : S.Ty} : Val S Γ .zero → ARgn S (A :: Γ) L → ARgn S Γ L
  /-- `let (x, y) = v; r` -/
  | letpair {Γ L : Ctx S} {A B : S.Ty} :
      Val S Γ (.prod A B) → ARgn S (B :: A :: Γ) L → ARgn S Γ L
  /-- `case v {ιl x : r, ιr y : s}` -/
  | case {Γ L : Ctx S} {A B : S.Ty} :
      Val S Γ (.sum A B) → ARgn S (A :: Γ) L → ARgn S (B :: Γ) L → ARgn S Γ L
  /-- `r where (ℓᵢ(xᵢ) : {tᵢ},)ᵢ`, declaring the labels `N` -/
  | wh {Γ L : Ctx S} (N : Ctx S) :
      ARgn S Γ (N ++ L) → (∀ ⦃A : S.Ty⦄, Var N A → ARgn S (A :: Γ) (N ++ L)) → ARgn S Γ L

namespace ARgn

variable {Γ Δ : Ctx S} {K L : Ctx S}

/-- An ANF region is a region.  A value and a pure instruction are bound at the effect `pure`. -/
def rgn : {Γ L : Ctx S} → ARgn S Γ L → Rgn S Γ L
  | _, _, .br ℓ v => .br ℓ v.tm
  | _, _, .let_ v r => .let_ v.tm r.rgn
  | _, _, .pop p v r => .let_ (Tm.pop p v.tm) r.rgn
  | _, _, .eop f v r => .let_ (Tm.eop f v.tm.up) r.rgn
  | _, _, .abort v r => .let_ (Tm.abort v.tm) r.rgn
  | _, _, .letpair v r => .letpair v.tm r.rgn
  | _, _, .case v r s => .case v.tm r.rgn s.rgn
  | _, _, .wh N r W => .wh N r.rgn fun _ x => (W x).rgn

/-- Rename the value variables of an ANF region. -/
def ren : {Γ Δ L : Ctx S} → ARgn S Γ L → Ren Γ Δ → ARgn S Δ L
  | _, _, _, .br ℓ v, ρ => .br ℓ (v.ren ρ)
  | _, _, _, .let_ v r, ρ => .let_ (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, .pop p v r, ρ => .pop p (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, .eop f v r, ρ => .eop f (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, .abort v r, ρ => .abort (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, .letpair v r, ρ => .letpair (v.ren ρ) (r.ren ρ.lift.lift)
  | _, _, _, .case v r s, ρ => .case (v.ren ρ) (r.ren ρ.lift) (s.ren ρ.lift)
  | _, _, _, .wh N r W, ρ => .wh N (r.ren ρ) fun _ x => (W x).ren ρ.lift

/-- Rename the labels of an ANF region. -/
def lren : {Γ K K' : Ctx S} → ARgn S Γ K → Ren K K' → ARgn S Γ K'
  | _, _, _, .br ℓ v, κ => .br (κ ℓ) v
  | _, _, _, .let_ v r, κ => .let_ v (r.lren κ)
  | _, _, _, .pop p v r, κ => .pop p v (r.lren κ)
  | _, _, _, .eop f v r, κ => .eop f v (r.lren κ)
  | _, _, _, .abort v r, κ => .abort v (r.lren κ)
  | _, _, _, .letpair v r, κ => .letpair v (r.lren κ)
  | _, _, _, .case v r s, κ => .case v (r.lren κ) (s.lren κ)
  | _, _, _, .wh N r W, κ =>
      .wh N (r.lren (Ren.appLift N κ)) fun _ x => (W x).lren (Ren.appLift N κ)

end ARgn

/-! ## Strict regions -/

/-- Strict regions ([SSA] Figure 25, ssa.md §1.4): `SRgn S Γ L` is `Γ ⊢ᵇ β ▷ L`,

    β ::= τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ | let x = a; β | let (x, y) = v; β

where `τ` is a terminator of ordinary SSA (`br ℓ v`, a case on a value whose branches are
terminators, or `abort v`), and `a` is a value or an instruction applied to a value.  Every
block carries a where-block, declaring the labels `N`, which is empty when it dominates
nothing.  The constructors for the lets are those of `Blk`. -/
inductive SRgn (S : Sig) : Ctx S → Ctx S → Type
  /-- `τ where (ℓᵢ(xᵢ) : {βᵢ},)ᵢ`, declaring the labels `N` -/
  | tmr {Γ L : Ctx S} (N : Ctx S) :
      Tmr S Γ (N ++ L) → (∀ ⦃A : S.Ty⦄, Var N A → SRgn S (A :: Γ) (N ++ L)) → SRgn S Γ L
  /-- `let x = v; β` -/
  | let_ {Γ L : Ctx S} {A : S.Ty} : Val S Γ A → SRgn S (A :: Γ) L → SRgn S Γ L
  /-- `let x = p(v); β`, for a pure instruction `p` -/
  | pop {Γ L : Ctx S} (p : S.POp) :
      Val S Γ (S.psrc p) → SRgn S (S.ptrg p :: Γ) L → SRgn S Γ L
  /-- `let x = f(v); β`, for an effectful instruction `f` -/
  | eop {Γ L : Ctx S} (f : S.EOp) :
      Val S Γ (S.esrc f) → SRgn S (S.etrg f :: Γ) L → SRgn S Γ L
  /-- `let (x, y) = v; β` -/
  | letpair {Γ L : Ctx S} {A B : S.Ty} :
      Val S Γ (.prod A B) → SRgn S (B :: A :: Γ) L → SRgn S Γ L

namespace SRgn

variable {Γ Δ : Ctx S} {K L N N₁ N₂ : Ctx S}

/-- A strict region is a region: the terminator by `Tmr.rgn`, and the lets as in `Blk.lets`. -/
def rgn : {Γ L : Ctx S} → SRgn S Γ L → Rgn S Γ L
  | _, _, .tmr N τ W => .wh N τ.rgn fun _ x => (W x).rgn
  | _, _, .let_ v β => .let_ v.tm β.rgn
  | _, _, .pop p v β => .let_ (Tm.pop p v.tm) β.rgn
  | _, _, .eop f v β => .let_ (Tm.eop f v.tm.up) β.rgn
  | _, _, .letpair v β => .letpair v.tm β.rgn

/-- Rename the value variables of a strict region. -/
def ren : {Γ Δ L : Ctx S} → SRgn S Γ L → Ren Γ Δ → SRgn S Δ L
  | _, _, _, .tmr N τ W, ρ => .tmr N (τ.ren (Ren.id _) ρ) fun _ x => (W x).ren ρ.lift
  | _, _, _, .let_ v β, ρ => .let_ (v.ren ρ) (β.ren ρ.lift)
  | _, _, _, .pop p v β, ρ => .pop p (v.ren ρ) (β.ren ρ.lift)
  | _, _, _, .eop f v β, ρ => .eop f (v.ren ρ) (β.ren ρ.lift)
  | _, _, _, .letpair v β, ρ => .letpair (v.ren ρ) (β.ren ρ.lift.lift)

/-- Rename the labels of a strict region. -/
def lren : {Γ K K' : Ctx S} → SRgn S Γ K → Ren K K' → SRgn S Γ K'
  | _, _, _, .tmr N τ W, κ =>
      .tmr N (τ.ren (Ren.appLift N κ) (Ren.id _)) fun _ x => (W x).lren (Ren.appLift N κ)
  | _, _, _, .let_ v β, κ => .let_ v (β.lren κ)
  | _, _, _, .pop p v β, κ => .pop p v (β.lren κ)
  | _, _, _, .eop f v β, κ => .eop f v (β.lren κ)
  | _, _, _, .letpair v β, κ => .letpair v (β.lren κ)

/-- The blocks `(W₁, W₂)`, in the label context `(N₂ ++ N₁) ++ L`, as `Rgn.catBlocks`. -/
def catBlocks (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    ∀ ⦃A : S.Ty⦄, Var (N₂ ++ N₁) A → SRgn S (A :: Γ) ((N₂ ++ N₁) ++ L) :=
  fun A z => Var.appCases N₂ (motive := fun _ => SRgn S (A :: Γ) ((N₂ ++ N₁) ++ L))
    (fun y => (W₂ y).lren (Ren.assocInv N₂)) (fun x => (W₁ x).lren (Ren.assocInv N₂)) z

/-- `SSAa` of ssa.md §4.2 ([SSA] equation 28), on a region that is already strict: `β.whS N W`
is `β where W` with the where-block `W` moved down to the terminator of `β`, and put before the
where-block that is there.

In ssa.md `SSAa(r, G)` takes an ANF region `r` and the where-blocks `G` collected so far.  Here
`SSAa(r, G)` is `(SSA r).whS G`. -/
def whS : {Γ L : Ctx S} → (N : Ctx S) → SRgn S Γ (N ++ L) →
    (∀ ⦃A : S.Ty⦄, Var N A → SRgn S (A :: Γ) (N ++ L)) → SRgn S Γ L
  | _, _, N, .tmr N' τ W', W =>
      .tmr (N' ++ N) (τ.ren (Ren.assocInv N') (Ren.id _))
        (catBlocks (fun _ x => (W x).lren (Ren.appR N')) W')
  | _, _, N, .let_ v β, W => .let_ v (whS N β fun _ x => (W x).ren Ren.wk.lift)
  | _, _, N, .pop p v β, W => .pop p v (whS N β fun _ x => (W x).ren Ren.wk.lift)
  | _, _, N, .eop f v β, W => .eop f v (whS N β fun _ x => (W x).ren Ren.wk.lift)
  | _, _, N, .letpair v β, W =>
      .letpair v (whS N β fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift)

end SRgn

/-! ## `ANFlet` and `ANF` -/

/-- `ANFlet(x, a[ρ], r)`: the function `ANFlet` of ssa.md §4.2 ([SSA] equation 19), with a
renaming accumulated so that the recursion is structural, as in `Tm.Cren`.  `ANFlet` itself is
the case of the identity renaming.

Differences from ssa.md:

* There is no test for an atomic expression: the clause for each constructor is the general one,
  and a subexpression is named also when it is a variable.
* `iter`, which is not an expression of ssa.md §2.1, has a clause: the loop is a where-block,

      ANFlet(x, iter a {ιr y : b}, r)
        = ANFlet(y, a, br ℓ y where ℓ(y) : {ANFlet(z, b, case z {ιl x : r, ιr y : br ℓ y})}). -/
def ANFren : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Ren Γ Δ →
    ARgn S (A :: Δ) L → ARgn S Δ L
  | _, _, _, _, _, .var x, ρ, r => .let_ (.var (ρ x)) r
  | _, _, _, _, _, .pop p a, ρ, r => ANFren a ρ (.pop p (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .eop f a, ρ, r => ANFren a ρ (.eop f (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .let_ a b, ρ, r => ANFren a ρ (ANFren b ρ.lift (r.ren Ren.wk.lift))
  | _, _, _, _, _, .unit, _, r => .let_ .unit r
  | _, _, _, _, _, .pair a b, ρ, r =>
      ANFren a ρ (ANFren b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .letpair a b, ρ, r =>
      ANFren a ρ (.letpair (.var .z)
        (ANFren b (ρ.comp Ren.wk).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
  | _, _, _, _, _, .inl a, ρ, r => ANFren a ρ (.let_ (.inl (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .inr a, ρ, r => ANFren a ρ (.let_ (.inr (.var .z)) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .case a b c, ρ, r =>
      ANFren a ρ (.case (.var .z)
        (ANFren b (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift))
        (ANFren c (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)))
  | _, _, _, _, _, .abort a, ρ, r => ANFren a ρ (.abort (.var .z) (r.ren Ren.wk.lift))
  | _, _, _, _, _, .iter (A := A) a b, ρ, r =>
      ANFren a ρ (.wh [A] (.br .z (.var .z)) fun _ x =>
        match x with
        | .z => ANFren b (ρ.comp Ren.wk).lift
            (.case (.var .z)
              ((r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A]))
              (.br .z (.var .z))))

/-- `ANFlet(x, a, r)` (ssa.md §4.2, [SSA] equation 19). -/
abbrev ANFlet {ε : Eff} {Γ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (r : ARgn S (A :: Γ) L) : ARgn S Γ L :=
  ANFren a (Ren.id Γ) r

/-! ## (a): `ANFlet(x, a, r) ≈ let x = a; r` -/

/-! ## `ANF`, and (b): `ANF(r) ≈ r` -/

/-- `ANF(r)` (ssa.md §4.2, [SSA] equation 20). -/
def _root_.SSA.Rgn.ANF : {Γ L : Ctx S} → Rgn S Γ L → ARgn S Γ L
  | _, _, .br ℓ a => ANFlet a (.br ℓ (.var .z))
  | _, _, .let_ a r => ANFlet a r.ANF
  | _, _, .letpair e r => ANFlet e (.letpair (.var .z) (r.ANF.ren Ren.wk.lift.lift))
  | _, _, .case e r s =>
      ANFlet e (.case (.var .z) (r.ANF.ren Ren.wk.lift) (s.ANF.ren Ren.wk.lift))
  | _, _, .wh N r W => .wh N r.ANF fun _ x => (W x).ANF

/-! ## `SSA`, and (c): `SSA(r) ≈ r` -/

/-- The blocks `(ℓ_l(x) : {t₁}, ℓ_r(y) : {t₂})`. -/
def SRgn.caseBlocks {Γ K : Ctx S} {A B : S.Ty} (t₁ : SRgn S (A :: Γ) K) (t₂ : SRgn S (B :: Γ) K) :
    ∀ ⦃C : S.Ty⦄, Var [A, B] C → SRgn S (C :: Γ) K
  | _, .z => t₁
  | _, .s .z => t₂

namespace ARgn

variable {Γ : Ctx S} {L : Ctx S}

/-- `SSA(r)` of ssa.md §4.2 ([SSA] equation 28) for an ANF region `r`, with the replacement of
`let x = abort v; β` by `abort v where ()` that makes it `strict`:

    SSA(br ℓ v)                         =  br ℓ v where ()
    SSA(let x = a; r)                   =  let x = a; SSA(r)                  (let (x, y) likewise)
    SSA(let x = abort v; r)             =  abort v where ()
    SSA(case v {ιl x : s, ιr y : t})    =  (case v {ιl x : br ℓ_l x, ιr y : br ℓ_r y})
                                             where (ℓ_l(x) : {SSA(s)}, ℓ_r(y) : {SSA(t)})
    SSA(r where (ℓᵢ(xᵢ) : {tᵢ},)ᵢ)      =  SSAa(SSA(r), (ℓᵢ(xᵢ) : {SSA(tᵢ)},)ᵢ)

where `SSAa(β, W)` is `SRgn.whS`.  Differences from ssa.md: there `SSA(r) = SSAa(ANF(r), ·)`, and
`SSAa` calls `SSA`, and so `ANF`, on the branches of a case and on the blocks of a where-block,
which are already in ANF.  Here `SSA` is applied to an ANF region and does not call `ANF`, so it
is structurally recursive; and the where-blocks are collected on the way up, by `SRgn.whS`,
instead of on the way down. -/
def ssa : {Γ L : Ctx S} → ARgn S Γ L → SRgn S Γ L
  | _, _, .br ℓ v => .tmr [] (.br ℓ v) fun _ x => nomatch x
  | _, _, .let_ v r => .let_ v r.ssa
  | _, _, .pop p v r => .pop p v r.ssa
  | _, _, .eop f v r => .eop f v r.ssa
  | _, _, .abort v _ => .tmr [] (.abort v) fun _ x => nomatch x
  | _, _, .letpair v r => .letpair v r.ssa
  | _, _, .case (A := A) (B := B) v r s =>
      .tmr [A, B] (.case v (.br .z (.var .z)) (.br (.s .z) (.var .z)))
        (SRgn.caseBlocks (r.ssa.lren (Ren.appR [A, B])) (s.ssa.lren (Ren.appR [A, B])))
  | _, _, .wh N r W => r.ssa.whS N fun _ x => (W x).ssa

end ARgn

/-! ## (R2) -/

/-- `strict(r)` (ssa.md §4.2).  Its type is the first two parts of (R2): `strict(r)` is a strict
region, with the typing of `r`. -/
def _root_.SSA.Rgn.strict {Γ L : Ctx S} (r : Rgn S Γ L) : SRgn S Γ L := r.ANF.ssa

/-- A region is strict when it is the region of an `SRgn`. -/
def _root_.SSA.Rgn.IsStrict {Γ L : Ctx S} (r : Rgn S Γ L) : Prop := ∃ β : SRgn S Γ L, β.rgn = r

/-! ## (R1): `reg(D)` is strict -/

/-- The bindings of a block, in front of a strict region. -/
def Blk.splug {L : Ctx S} : {Γ Δ J : Ctx S} → Blk S Γ Δ J → SRgn S (ext Γ Δ) L → SRgn S Γ L
  | _, _, _, .end_ _, q => q
  | _, _, _, .let_ v β, q => .let_ v (β.splug q)
  | _, _, _, .pop p v β, q => .pop p v (β.splug q)
  | _, _, _, .eop f v β, q => .eop f v (β.splug q)
  | _, _, _, .letpair v β, q => .letpair v (β.splug q)

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- `reg(D)` as a strict region: the definition of `Der.reg`, with the where-block built by the
constructor of `SRgn`. -/
def Der.sreg (G : Prog P) : {Γs : Ctx S} → {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} →
    {Ks : Ctx S} → {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} → {n : Option (P.KLab keep)} →
    P.Der keep par Γs νΓ Ks νK n → SRgn S (ent (n.map Subtype.val) ++ Γs) Ks
  | _, _, _, _, _, .dom n C _ _ _ _ _ ρ _ κ _ sub =>
      let β := (G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)
      β.splug (.tmr C β.tmr fun _ c => (sub c).sreg G)

end Iface

end Ord

end SSA
