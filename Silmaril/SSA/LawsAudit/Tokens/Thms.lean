module

public import Silmaril.SSA.LawsAudit.Tokens.Defs
public import Silmaril.SSA.ClosedPoolSafety.Standard.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Thms
import Silmaril.Proofs.SSA.LawsAudit.Tokens.Thms

/-!
# Token entailments and the limits of exclusivity

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.6, 3.11–12, `proofs-syntax.md` S5 and `equations.md` §4.12.
The splitting proof generalizes his `Std.cellA_split`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Tokens

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- Two framed assertions that each require an obligation token have empty product. -/
theorem obligations {P F : CAssn T Γ}
    (hp : ∀ γ z, z ∈ P.sat γ → z.2 ≠ Obs.none)
    (hf : ∀ γ z, z ∈ F.sat γ → z.2 ≠ Obs.none) : P.star F = .bot :=
  Proofs.obligations hp hf

/-- Even handles carrying different formulas cannot name the same thread twice. -/
theorem handles (x : Tm S .pure Γ (.base T.tid)) (P Q : FmlIn T Γ) :
    (handle x P).star (handle x Q) = .bot :=
  Proofs.handles x P Q

variable {q r : ℚ} {hq : 0 < q} {hr : 0 < r} {uq : q ≤ 1} {ur : r ≤ 1}
  {v : Tm S .pure Γ (.base T.lck)} {A B : FmlIn T Γ}

/-- Compatible shares agree on the closed formula, respect the unit bound
and cannot both be held. -/
theorem shares {s t : Bool} {γ : I.env Γ} {z : LPart 𝔸 W T.Fml}
    (h : z ∈ ((cellA q hq uq s v A).star (cellA r hr ur t v B)).sat γ) :
    A.at γ = B.at γ ∧ q + r ≤ 1 ∧ ¬ (s = true ∧ t = true) :=
  Proofs.shares h

/-- Split a plain or held share. The second share is plain. -/
theorem split (s : Bool) (u : q + r ≤ 1) :
    (cellA q hq uq s v A).star (lockA r hr ur v A) =
      cellA (q + r) (add_pos hq hr) u s v A :=
  Proofs.split s u

/-- In opposite orders the second total acquire would require opposite
strict inequalities, even for different initial obligations. -/
theorem incompatible_orders {i j : ℕ} {m n : WithTop ℕ} {U V : Finset ℕ}
    (h : Below j m (insert i U)) : ¬ Below i n (insert j V) :=
  Proofs.incompatible_orders h

open SSA.Std ThreadCounterexamples ClosedPoolSafety

/-- A genuine total typing. Neither the parent nor the child joins or detaches. -/
theorem keep_total :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (kept 𝔸) (keep 𝔸) (root 𝔸 [])
      (Fx.both Fx.nbOnly (Fx.both Fx.one Fx.one))) :=
  Proofs.keep_total

/-- A finite scheduler exit exists from the empty heap beside every heap frame. -/
theorem keep_exits (g : Heap 𝔸) :
    ∃ B a w, (model 𝔸).M.PoolExits (closedPool (keep 𝔸)) g B a w :=
  Proofs.keep_exits g

end SSA.LawsAudit.Tokens
