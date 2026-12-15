module

public import Silmaril.SSA.Krishnaswami.Lex.Flat.Thms
public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Back.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Back from the label calculus (ssa.md §2.8)

`LTm.back` is the translation `B` from λ_lab to lexical SSA.  A region `Γ | k : L ⊢ r : R` is
sent to a region `Γ ⊢ B(r) ▷ L̂`, and a label term `Γ | k : L ⊢ t : M` to the family `fam(t)` of
regions `Γ, x : A_m ⊢ fam(t)_m ▷ L̂`, one for each leaf `m` of `M`.  Such a family is a label
substitution `M̂ ⇝ L̂` (`Rgn.LSubst`), and the record `Rec_t = ⟨λx. ⟦fam(t)_m⟧⟩_m` of ssa.md is
`LSubst.tr`.

* (B1) is the type of `LTm.back`: the syntax is intrinsically typed.
* (B2) is `LTm.back_round`, with the two statements `LTm.tr_back` (regions) and
  `LTm.tr_back_fam` (label terms), and `LTm.tr_back_rcd` for the form
  `Rec_t[flat_L / k] = flat_M[t/k]`.
* (B3) is `Rgn.back_tr`.

Stoup variables.  ssa.md names the leaves of a stoup `k : L` by `k.p`, and asks that the stoup
variables bound in a term be distinct, so that the leaves of different stoups are different
labels.  Here a term has one stoup, which is an index of `LTm`, and a label is a position in a
label context.  A where-block declares the labels `leaves M` in front of the label context it
is put in, so the labels of the stoup it binds are new positions.  The condition that stoup
variables are renamed apart is therefore vacuous in this encoding, in (B1), (B2) and (B3).
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K L N : Ctx S}

/-- `abort a`, for pure `a : 0` (ssa.md §2.2): `br ℓ a where ℓ(z) : {br ℓ z}`. -/
def abort (a : Tm S .pure Γ .zero) : Rgn S Γ L :=
  .wh [.zero] (.br .z a) fun _ x => .br x.appL (.var .z)

/-- `⟦abort a⟧ = abort a` (ssa.md §2.2). -/
theorem tr_abort (a : Tm S .pure Γ .zero) : LEqv (abort (L := L) a).tr (.abort a) := by
  simpa only [LTm.subst₁_wk] using (LEqv.zero_eta a (abort (L := L) a).tr.wk).symm

/-- `b where (ℓ(x) : {W_ℓ},)_{ℓ ∈ N}`, for a region `b` in label context `N` and blocks `W_ℓ` in
label context `K`, both weakened to `K, N`.  The blocks do not jump to each other. -/
def sletWh (N : Ctx S) (W : LSubst S Γ N K) (b : Rgn S Γ N) : Rgn S Γ K :=
  .wh N (b.lren Ren.appL) fun _ x => (W x).lren (Ren.appR N)

/-- The family with one member. -/
def single {A : S.Ty} (r : Rgn S (A :: Γ) K) : LSubst S Γ [A] K
  | _, .z => r

/-- The type of `B(u)`, for `u` of computation type `P` in a stoup with leaves `K`: a region
in label context `K`, or a family of regions indexed by the leaves of a label type. -/
@[reducible]
def BackTy (Γ K : Ctx S) : S.CTy → Type
  | .reg => Rgn S Γ K
  | .lab M => LSubst S Γ (leaves M) K

/-- The clause of `B` and of `fam` for the stoup let `let k' = t; u`, given `fam(t)` and
`B(u)` or `fam(u)`:  `B(u) where (k'.m(x) : {fam(t)_m},)_m`. -/
def backSlet {M : S.LTy} (f : LSubst S Γ (leaves M) K) :
    (P : S.CTy) → BackTy Γ (leaves M) P → BackTy Γ K P
  | .reg, b => sletWh (leaves M) f b
  | .lab _, g => fun _ m => sletWh (leaves M) f.wk (g m)

/-- The clause of `fam` for `fix s (k'. t)`, given `fam(s)` and `fam(t)`:
`(br k'.r·m x where (k'.r·m'(x') : {fam(t)_m'},)_m') where (k'.l·p(x') : {fam(s)_p},)_p`. -/
def backFix {L' M : S.LTy} (fs : LSubst S Γ (leaves L') K)
    (ft : LSubst S Γ (leaves M) (leaves M ++ leaves L')) : LSubst S Γ (leaves M) K :=
  fun _ m =>
    .wh (leaves L')
      (.wh (leaves M) (.br m.appL (.var .z)) fun _ m' =>
        (ft.wk m').lren (Ren.appLift (leaves M) Ren.appL))
      fun _ p => (fs.wk p).lren (Ren.appR (leaves L'))

end Rgn

namespace LTm

open Rgn

variable {Γ : Ctx S}

/-- The translation `B` of ssa.md §2.8, for regions and label terms at once: `B(r)` for a
region `r`, and the family `fam(t)` for a label term `t`.  Its type is (B1). -/
def back : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → BackTy Γ (leaves L) P
  | _, _, _, .stoup => fun _ x => .br x (.var .z)
  | _, _, _, .fst (M₂ := M₂) t => fun _ m => back t (Var.appR (leaves M₂) m)
  | _, _, _, .snd t => fun _ m => back t m.appL
  | Γ, L, _, .pair (M₂ := M₂) t s => fun A m =>
      Var.appCases (leaves M₂) (motive := fun _ => Rgn S (A :: Γ) (leaves L))
        (fun y => back s y) (fun y => back t y) m
  | _, _, _, .top => fun _ m => nomatch m
  | _, _, _, .lam r => single (back r)
  | _, _, _, .fix s t => backFix (back s) (back t)
  | _, _, _, .app t v => (back t .z).subst₁ v
  | _, _, _, .let_ v r => .let_ v (back r)
  | _, _, _, .op f v r => .let_ (.eop f v.up) (back r)
  | _, _, _, .letpair v r => .letpair v (back r)
  | _, _, _, .case v r₁ r₂ => .case v (back r₁) (back r₂)
  | _, _, _, .abort v => Rgn.abort v
  | _, _, P, .slet t u => backSlet (back t) P (back u)

/-- (B1), ssa.md §2.8, for regions: `Γ ⊢ B(r) ▷ L̂`. -/
abbrev backRgn {L : S.LTy} (r : Reg S Γ L) : Rgn S Γ (leaves L) := r.back

/-- (B1), ssa.md §2.8, for label terms: `Γ, x : A_m ⊢ fam(t)_m ▷ L̂` for every leaf `m` of `M`. -/
abbrev fam {L M : S.LTy} (t : Lbl S Γ L M) : LSubst S Γ (leaves M) (leaves L) := t.back

/-- The statement of (B2) for `u` of computation type `P`, with `b` for `B(u)`. -/
def Round {L : S.LTy} : (P : S.CTy) → LTm S Γ L P → BackTy Γ (leaves L) P → Prop
  | .reg, r, b => LEqv (b.tr.ssubst (flat L)) r
  | .lab M, t, f =>
      ∀ ⦃A : S.Ty⦄ (m : Var (leaves M) A), LEqv (.lam ((f m).tr.ssubst (flat L))) (leaf m t)

end LTm

/-! ## (B3) -/

/-- The leaf of `⟦K⟧` at the position of a label of `K`: `leaves(k : ⟦K⟧)` has the argument
types of `K`, in order. -/
def Ren.ofLty : (K : Ctx S) → Ren (leaves (lty K)) K
  | [], _, x => nomatch x
  | _ :: _, _, .z => .z
  | _ :: K, _, .s x => .s (Ren.ofLty K x)

/-- The label of `K` at the position of a leaf of `⟦K⟧`. -/
def Ren.toLty : (K : Ctx S) → Ren K (leaves (lty K))
  | _ :: _, _, .z => .z
  | _ :: K, _, .s x => .s (Ren.toLty K x)

end SSA
