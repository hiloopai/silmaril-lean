module

import Silmaril.SSA.HavocResponse.Thms
import Silmaril.SSA.ContextsComparison.ActionRules.Thms

/-!
# Comparing the two concurrent tables on the same free response

A client of the new independence proof for
[Neel Krishnaswami's SSA](../../NOTICES/KrishnaswamiSSA).
The heap contracts, input, response and exit are the same in both judgments.
-/

namespace SSA.HavocResponse.Client

open Ref SepAlg SSA.Std HavocDerivations ContextsComparison
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "Q" => Free.footprint 𝔸
local notation "addr" => Free.address
local notation "sp" => Specs.sp (specs 𝔸) SEOp.free

example : ∃ γ, ((Free.entry 𝔸).sat γ).Nonempty := Free.entry_inhabited 𝔸

example (γ : (model 𝔸).env Free.ctx) {p : Heap 𝔸} (hp : p ∈ (Q).sat γ) :
    (((Q).wk (A := .unit)).fam γ).Determinate ∧ p.dom.card ≤ 3 :=
  ⟨Free.precise 𝔸 γ, Free.bound 𝔸 γ hp⟩

example (p : Placement) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (resultType Q .free addr .unit)
      (p.region Q .free addr (response .unit)) (liftA T ((Q).star ((sp).preAt addr .unit))) Fx.none) :=
  Free.typed 𝔸 p

example :
    TEqAt (Free.target 𝔸) (Free.program 𝔸 .both) (Free.program 𝔸 .after) (Free.entry 𝔸) ∧
      PoolEqAt (Free.program 𝔸 .both) (Free.program 𝔸 .after) (Free.entry 𝔸) :=
  Free.standard 𝔸

-- Expand the aliases to check the exact unframed test of response_iff.
example (b : Bool) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b (resultType Q .free addr .unit)
      (CTm.havoc Q (.op SEOp.free addr (CTm.havoc (Q).wk (response .unit))))
      (.op SEOp.free addr (CTm.havoc (Q).wk (response .unit)))
      (liftA T ((Q).star ((sp).preAt addr .unit)))) :=
  Free.not_derivable 𝔸 b

-- The printed absorption rule and the two pinned typings suffice in the extension.
example (b : Bool) :
    CDer (specs 𝔸) (eff 𝔸) (ActionRules.Laws 𝔸)
      (.eqReg b (Free.target 𝔸) (Free.program 𝔸 .both) (Free.program 𝔸 .after) (Free.entry 𝔸)) := by
  have guard : (Free.entry 𝔸).Entails ((Free.entry 𝔸).star .top) :=
    fun _ _ hp => ⟨_, _, hp, trivial, join_emp _⟩
  exact .law' (.ax (ActionRules.Laws.absorb (f := .free) (v := addr) .unit (response .unit) (Free.precise 𝔸) guard))
    (ActionRules.of_pinned (Free.typed 𝔸 .both)) (ActionRules.of_pinned (Free.typed 𝔸 .after))

end SSA.HavocResponse.Client
