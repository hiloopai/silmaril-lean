module

public import Silmaril.SSA.HavocResponse.Free.Defs
public import Silmaril.SSA.HavocResponse.Peak.Thms
public import Silmaril.SSA.HavocResponse.Sound.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocResponse.Free

/-!
# Independence of concurrent havoc-past for free

Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md` §4.8,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See [the notice](../../../NOTICES/KrishnaswamiSSA). The interpretation
and independence proof are new. The standard semantics validates the
equation. The original concurrent rules and full standard table cannot
derive it, even on a footprint of at most three cells.
-/

public section

namespace SSA.HavocResponse.Free

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "sp" => Specs.sp (specs 𝔸) SEOp.free

/-- A single environment suffices. The part can initially leave the
address free for a separate cell, but every selected refill needs it.
At either flag, no exit contract permits absorption at this input. -/
theorem obstruction {Q : Assn (model 𝔸) Γ} {a : Tm sig .pure Γ (.base .loc)}
    {γ : (model 𝔸).env Γ} {p : Heap 𝔸} {L : LTyR (thr 𝔸).parts Γ (.arr .unit)}
    (hd : ((Q.wk (A := .unit)).fam γ).Determinate) (hp : p ∈ Q.sat γ)
    (absent : (model 𝔸).val a γ ∉ p.dom)
    (need : ∀ q ∈ (selected Q).sat γ, (model 𝔸).val a γ ∈ q.dom) (b : Bool) :
    ¬ D (.eqReg b L (Placement.both.region Q .free a (response .unit))
      (Placement.after.region Q .free a (response .unit))
      (liftA (thr 𝔸) (Q.star ((sp).preAt a .unit)))) :=
  fun h => Proofs.separation hd hp absent (select_nonempty hp) need (region h).2.2

variable (𝔸)
local notation "Q" => footprint 𝔸

/-- The ghost predicate determines the split, including at aliased inputs. -/
theorem precise (γ : (model 𝔸).env ctx) : (((Q).wk (A := .unit)).fam γ).Determinate :=
  Proofs.precise γ

/-- The part need not have a fixed domain, but its size is uniformly bounded. -/
theorem bound (γ : (model 𝔸).env ctx) {p : Heap 𝔸} (hp : p ∈ (Q).sat γ) : p.dom.card ≤ 3 :=
  Proofs.bound γ hp

/-- Each placement has an original partial typing at the exact response contract. -/
theorem typed (p : Placement) : D (.reg .part (target 𝔸) (program 𝔸 p) (entry 𝔸) Fx.none) :=
  Proofs.typed 𝔸 p

/-- Both standard comparisons hold at the declared split. -/
theorem standard :
    TEqAt (target 𝔸) (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸) ∧
      PoolEqAt (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸) :=
  Proofs.standard 𝔸

/-- With the selected refill, only the free-first program can exit on the witness input. -/
theorem separated :
    ¬ PoolEqAt (interpret (program 𝔸 .both)) (interpret (program 𝔸 .after)) (entry 𝔸) :=
  Proofs.separated 𝔸

/-- Some environment and owned part satisfy the exact split precondition. -/
theorem entry_inhabited : ∃ γ, ((entry 𝔸).sat γ).Nonempty := by
  by_contra h
  exact separated 𝔸 (fun γ q hq => (h ⟨γ, q, hq⟩).elim)

/-- The precise, separated response equation fails in the full original table
at each flag. There are no additional hypotheses on the interpretation. -/
theorem not_derivable (b : Bool) :
    ¬ D (.eqReg b (target 𝔸) (program 𝔸 .both) (program 𝔸 .after) (entry 𝔸)) :=
  Proofs.not_derivable 𝔸 b

/-- By `HavocDerivations.response_iff`, the schema for all frames, exits and
partially typed suffixes fails already for this one footprint and free call. -/
theorem not_universal (b : Bool) :
    ¬ ∀ (F : CAssn (thr 𝔸) ctx) (k : sig.LTy) (L : LTyR (thr 𝔸).parts ctx k)
      (r : CTm (thr 𝔸) (.unit :: ctx) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input (Q).wk ((sp).postAt address .unit) F.wk) ε) →
      D (.eqReg b L (Placement.both.region Q .free address r) (Placement.after.region Q .free address r)
        (input Q ((sp).preAt address .unit) F)) :=
  Proofs.not_universal 𝔸 b

end SSA.HavocResponse.Free
