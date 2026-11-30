module

public import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.Search

public section

open Cslib (SKI)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.SKI Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Nat.Partrec (Code)
open Relation (ReflTransGen)

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

theorem boundedHit_primrec : Primrec boundedHit := by
  have input := Primrec.fst.comp Primrec.unpair
  have fuel := Primrec.snd.comp Primrec.unpair
  have code := (Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.unpair.comp input))
  have arg := Primrec.snd.comp (Primrec.unpair.comp input)
  exact Primrec.option_isSome.comp (Code.primrec_evaln.comp ((fuel.pair code).pair arg))

theorem exists_testCode : ∃ q : Code, TestCode q := by
  have computable : Computable (fun m => if boundedHit m then 1 else 0 : Nat → Nat) :=
    (Primrec.cond boundedHit_primrec (Primrec.const 1) (Primrec.const 0)).to_comp.of_eq
      (fun m => by cases boundedHit m <;> rfl)
  obtain ⟨q, hq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp computable.partrec)
  exact ⟨q, fun m => congrFun hq m⟩

private theorem lambda_S (x y z : SKI) :
    ReflTransGen FullBeta (toLambda (ofSKI (SKI.S ⬝ x ⬝ y ⬝ z)))
      (toLambda (ofSKI (x ⬝ z ⬝ (y ⬝ z)))) := by
  let a := toLambda (ofSKI x)
  let b := toLambda (ofSKI y)
  let c := toLambda (ofSKI z)
  have ha : a.LC := closed_toLambda (closed_ofSKI x)
  have hb : b.LC := closed_toLambda (closed_ofSKI y)
  have hc : c.LC := closed_toLambda (closed_ofSKI z)
  have hS := closed_toLambda (closed_ofSKI .S)
  let tail₁ : Lambda :=
    .abs (.abs (.app (.app a (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
  have h₁ : CBN (.app (.app (.app (toLambda (ofSKI .S)) a) b) c)
      (.app (.app tail₁ b) c) :=
    .app hc (.app hb (.base (.beta hS ha)))
  have htail₁ : tail₁.LC := beta_lc hS ha
  let tail₂ : Lambda := .abs (.app (.app a (.bvar 0)) (.app b (.bvar 0)))
  have h₂ : CBN (.app (.app tail₁ b) c) (.app tail₂ c) := by
    have h := CBN.app hc (CBN.base (.beta htail₁ hb))
    simpa [tail₁, tail₂, open', openRec, open_lc _ _ _ ha] using h
  have htail₂ : tail₂.LC := by
    simpa [tail₁, tail₂, open', openRec, open_lc _ _ _ ha] using beta_lc htail₁ hb
  have h₃ : CBN (.app tail₂ c) (.app (.app a c) (.app b c)) := by
    have h := CBN.base (.beta htail₂ hc)
    simpa [tail₂, open', openRec, open_lc _ _ _ ha, open_lc _ _ _ hb] using h
  exact CBN.to_redex (.head h₁ (.head h₂ (.single h₃)))

private theorem lambda_K (x y : SKI) :
    ReflTransGen FullBeta (toLambda (ofSKI (SKI.K ⬝ x ⬝ y))) (toLambda (ofSKI x)) := by
  let a := toLambda (ofSKI x)
  let b := toLambda (ofSKI y)
  have ha : a.LC := closed_toLambda (closed_ofSKI x)
  have hb : b.LC := closed_toLambda (closed_ofSKI y)
  have hK := closed_toLambda (closed_ofSKI .K)
  have h₁ : CBN (.app (.app (toLambda (ofSKI .K)) a) b) (.app (.abs a) b) :=
    .app hb (.base (.beta hK ha))
  have habs : LC (.abs a) := beta_lc hK ha
  have h₂ : CBN (.app (.abs a) b) a := by
    simpa only [open', open_lc 0 b a ha] using CBN.base (.beta habs hb)
  exact CBN.to_redex (.head h₁ (.single h₂))

private theorem lambda_red {s t : SKI} (h : SKI.Red s t) :
    ReflTransGen FullBeta (toLambda (ofSKI s)) (toLambda (ofSKI t)) := by
  induction h with
  | red_S x y z => exact lambda_S x y z
  | red_K x y => exact lambda_K x y
  | red_I x =>
    exact .single (.base (.beta (closed_toLambda (closed_ofSKI .I))
      (closed_toLambda (closed_ofSKI x))))
  | red_head x x' y _ ih =>
    exact FullBeta.redex_app_l_cong ih (closed_toLambda (closed_ofSKI y))
  | red_tail x y y' _ ih =>
    exact FullBeta.redex_app_r_cong ih (closed_toLambda (closed_ofSKI x))

private theorem lambda_steps {s t : SKI} (h : ReflTransGen SKI.Red s t) :
    ReflTransGen FullBeta (toLambda (ofSKI s)) (toLambda (ofSKI t)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (lambda_red h)

private theorem probe_selector (b : Bool) :
    ReflTransGen FullBeta (toLambda (ofSKI (if b then SKI.TT else SKI.FF)))
      (toLambda (selector b)) := by
  cases b
  · exact .single (.base (.beta (closed_toLambda (closed_ofSKI .K))
      (closed_toLambda (closed_ofSKI .I))))
  · exact .refl

theorem query_correct_of_isChurch {q : Code} (hq : TestCode q) {input : Nat}
    {argument : SKI} (hArgument : SKI.IsChurch input argument) (fuel : Nat) :
    ReflTransGen FullBeta
      (toLambda (.app (.app (query q) (ofSKI argument)) (ofSKI (SKI.toChurch fuel))))
      (toLambda (selector (boundedHit (Nat.pair input fuel)))) := by
  let packed := Nat.pair input fuel
  let pair := SKI.NatPair ⬝ argument ⬝ SKI.toChurch fuel
  let probe := SKI.K ⬝ SKI.TT
  let no := SKI.FF
  have hPair : SKI.IsChurch packed pair :=
    SKI.natPair_correct input fuel _ _ hArgument (SKI.toChurch_correct fuel)
  have hVal : (if boundedHit packed then 1 else 0) ∈ q.eval packed := by
    rw [hq packed]
    exact Part.mem_some _
  have hProbe := q.toSKI_correct packed pair hPair _ hVal probe no
  have hApply : ReflTransGen SKI.Red ((queryPoly q).toSKI ⬝ argument ⬝ SKI.toChurch fuel)
      (q.toSKI ⬝ pair ⬝ probe ⬝ no) := by
    exact (queryPoly q).toSKI_correct [argument, SKI.toChurch fuel] rfl
  apply (lambda_steps hApply).trans
  apply ReflTransGen.trans _ (probe_selector (boundedHit packed))
  cases h : boundedHit packed
  · simpa [h, SKI.Church, no] using lambda_steps hProbe
  · have hsteps := (SKI.MRed.K SKI.TT no)
    simpa [h, SKI.Church, probe] using lambda_steps
      ((show ReflTransGen SKI.Red (q.toSKI ⬝ pair ⬝ probe ⬝ no) (probe ⬝ no) from
        by simpa [h, SKI.Church] using hProbe).trans hsteps)

theorem query_correct {q : Code} (hq : TestCode q) (input fuel : Nat) :
    ReflTransGen FullBeta
      (toLambda (.app (.app (query q) (ofSKI (SKI.toChurch input))) (ofSKI (SKI.toChurch fuel))))
      (toLambda (selector (boundedHit (Nat.pair input fuel)))) :=
  query_correct_of_isChurch hq (SKI.toChurch_correct input) fuel

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
