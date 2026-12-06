module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Defs
import Silmaril.Cerberus.Bmc.Cat.Thms

public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

local notation "P" => SimpleExpr.prim
local notation "S" => SetExpr.base
local notation "[s|" s "|]" => SimpleExpr.identity s
local notation "M(" η "," name ")" => SimpleExpr.ref (matrix η name)
local infixr:70 " &ᵣ " => SimpleExpr.inter
local infixr:70 " &ₛ " => SetExpr.inter
local infixr:55 " |ₛ " => SetExpr.union
local infixr:65 " ∖ᵣ " => SimpleExpr.diff
local infixr:60 " ;ᵣ " => SimpleExpr.seq
local infixr:55 " |ᵣ " => SimpleExpr.union
local infix:75 " ×ᵣ " => SimpleExpr.prod

variable {n : Nat} {η : Env n}

private def Forward (m : Matrix n) : Prop := ∀ {a b}, m.Holds a b → a < b

private theorem pathForward {r : Fin n → Fin n → Prop} (h : ∀ {a b}, r a b → a < b)
    {a b : Fin n} (p : Relation.TransGen r a b) : a < b := by
  induction p with
  | single step => exact h step
  | tail _ step ih => exact Fin.lt_trans ih (h step)

private theorem sbForward (h : ForwardInputs η) : Forward (matrix η "sb") := by
  intro a b edge
  change ((Expr.simple (P .po |ᵣ S .i ×ᵣ SetExpr.diff (S .m) (S .i))).evalBinding η id).Holds a b at edge
  obtain ⟨ha,hb,raw⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  rcases raw with po | ⟨init,_,ordinary⟩
  · exact h.po ha hb po
  · exact h.initial ha hb init (Bool.eq_false_iff.mpr ordinary)

private theorem noSwPrime (h : ForwardInputs η) {a b : Fin n} (ha : η.active a = true) :
    ¬ (matrix η "sw_prime").Holds a b := by
  intro edge
  let e : Expr (Matrix n) := .simple ([s| S .rel |ₛ S .acqRel |ₛ S .sc |] ;ᵣ M(η,"rs") ;ᵣ P .rf ;ᵣ
    [s| S .r &ₛ .compl (S .na) &ₛ (S .acq |ₛ S .acqRel |ₛ S .sc) |])
  change (e.evalBinding η id).Holds a b at edge
  have tag := (Expr.evalBinding_iff .. |>.mp edge).1
  change η.set .rel a = true ∨ η.set .acqRel a = true ∨ η.set .sc a = true at tag
  simp [(h.noRelease ha).1, (h.noRelease ha).2, h.noSC ha] at tag

private theorem noSw (h : ForwardInputs η) {a b : Fin n} : ¬ (matrix η "sw").Holds a b := by
  intro edge
  change ((Expr.simple (M(η,"sw_prime") |ᵣ P .asw)).evalBinding η id).Holds a b at edge
  obtain ⟨aa,ab,raw⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  rcases raw with p | asw
  · exact noSwPrime h aa p
  · change η.rel .asw a b = true at asw
    rw [h.noAsw aa ab] at asw
    contradiction

private theorem hbForward (h : ForwardInputs η) : Forward (matrix η "hb") := by
  intro a b edge
  change ((Expr.plus (M(η,"sb") |ᵣ M(η,"sw"))).evalBinding η id).Holds a b at edge
  refine pathForward ?_ (Expr.evalBinding_iff .. |>.mp edge).2.2
  intro a b step
  rcases step.2.2 with sb | sw
  · exact sbForward h sb
  · exact (noSw h sw).elim

private theorem moOperands {a b : Fin n} (e : (matrix η "mo").Holds a b) :
    η.active a = true ∧ η.active b = true ∧ η.rel .co a b = true := by
  change ((Expr.simple (P .co)).evalBinding η id).Holds a b at e
  exact (Expr.evalBinding_iff .. |>.mp e).2.2

private theorem moForward (h : ForwardInputs η) : Forward (matrix η "mo") :=
  fun edge => let ⟨aa,ab,co⟩ := moOperands edge; h.co aa ab co

private theorem frForward (h : ForwardInputs η) : Forward (matrix η "fr") := by
  intro a b edge
  change ((Expr.simple ((P .rfInv ;ᵣ M(η,"mo")) ∖ᵣ P .id)).evalBinding η id).Holds a b at edge
  obtain ⟨aa,ab,⟨s,as,rf,mo⟩,ne⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  have different : a ≠ b := fun eq => ne (by change decide (a = b) = true; simp [eq])
  exact h.fr aa ab as rf (moOperands mo).2.2 different

private theorem ecoForward (h : ForwardInputs η) : Forward (matrix η "eco") := by
  intro a b edge
  let e : Expr (Matrix n) := .simple (P .rf |ᵣ M(η,"mo") |ᵣ M(η,"fr") |ᵣ
    M(η,"mo") ;ᵣ P .rf |ᵣ M(η,"fr") ;ᵣ P .rf)
  change (e.evalBinding η id).Holds a b at edge
  obtain ⟨aa,ab,raw⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  rcases raw with rf | mo | fr | ⟨s,as,mo,rf⟩ | ⟨s,as,fr,rf⟩
  · exact h.rf aa ab rf
  · exact moForward h mo
  · exact frForward h fr
  · exact Fin.lt_trans (moForward h mo) (h.rf as ab rf)
  · exact Fin.lt_trans (frForward h fr) (h.rf as ab rf)

private theorem noFhb (h : ForwardInputs η) {a b : Fin n} (ha : η.active a = true) :
    ¬ (matrix η "fhb").Holds a b := by
  intro edge
  change ((Expr.simple ([s| S .f &ₛ S .sc |] ;ᵣ .optional (M(η,"hb")))).evalBinding η id).Holds a b at edge
  have sc : η.set .sc a = true := (Expr.evalBinding_iff .. |>.mp edge).1.2
  rw [h.noSC ha] at sc
  contradiction

private theorem noPscBase (h : ForwardInputs η) {a b : Fin n} : ¬ (matrix η "psc_base").Holds a b := by
  intro edge
  let e : Expr (Matrix n) := .simple (([s| S .sc |] |ᵣ M(η,"fhb")) ;ᵣ M(η,"scb") ;ᵣ
    ([s| S .sc |] |ᵣ M(η,"hbf")))
  change (e.evalBinding η id).Holds a b at edge
  obtain ⟨aa,_,k,_,head,_⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  rcases head with ⟨_,sc⟩ | fhb
  · change η.set .sc a = true at sc
    rw [h.noSC aa] at sc
    contradiction
  · exact noFhb h aa fhb

private theorem noPscF (h : ForwardInputs η) {a b : Fin n} (ha : η.active a = true) :
    ¬ (matrix η "psc_f").Holds a b := by
  intro edge
  let e : Expr (Matrix n) := .simple ([s| S .f &ₛ S .sc |] ;ᵣ
    (M(η,"hb") |ᵣ M(η,"hb") ;ᵣ M(η,"eco") ;ᵣ M(η,"hb")) ;ᵣ [s| S .f &ₛ S .sc |])
  change (e.evalBinding η id).Holds a b at edge
  have sc : η.set .sc a = true := (Expr.evalBinding_iff .. |>.mp edge).1.2
  rw [h.noSC ha] at sc
  contradiction

private theorem noPsc (h : ForwardInputs η) {a b : Fin n} : ¬ (matrix η "psc").Holds a b := by
  intro edge
  change ((Expr.simple (M(η,"psc_base") |ᵣ M(η,"psc_f"))).evalBinding η id).Holds a b at edge
  obtain ⟨aa,_,base | f⟩ := (Expr.evalBinding_iff .. |>.mp edge).2.2
  · exact noPscBase h base
  · exact noPscF h aa f

private theorem forwardSeq {r s : Matrix n} (hr : Forward r) (hs : Forward s) :
    Forward (((SimpleExpr.ref r ;ᵣ SimpleExpr.ref s).eval η id).guard η.active) := by
  intro a b edge
  obtain ⟨_,_,i,_,left,right⟩ := (SimpleExpr.guarded_eval_iff .. |>.mp edge)
  exact Fin.lt_trans (hr left) (hs right)

private theorem irreflexive {m : Matrix n} (h : Forward m) : CheckKind.irreflexive.test m = true :=
  (CheckKind.test_iff ..).mpr (fun _ edge => Fin.lt_irrefl _ (h edge))

private theorem acyclic {m : Matrix n} (h : Forward m) : CheckKind.acyclic.test m = true :=
  (CheckKind.test_iff ..).mpr (fun _ path => Fin.lt_irrefl _ (pathForward h path))

theorem acceptsForwardProof (h : ForwardInputs η) : program.evalChecks η = .ok [true,true,true,true,true] := by
  change Except.ok [CheckKind.irreflexive.test (coherence η),
    CheckKind.irreflexive.test ((matrix η "eco").guard η.active),
    CheckKind.irreflexive.test (((M(η,"fr") ;ᵣ M(η,"mo")).eval η id).guard η.active),
    CheckKind.acyclic.test ((matrix η "psc").guard η.active),
    CheckKind.acyclic.test (sbRf η)] = _
  have coh : Forward (coherence η) := forwardSeq (hbForward h) (ecoForward h)
  have eco : Forward ((matrix η "eco").guard η.active) := fun edge => ecoForward h ((Bool.and_eq_true_iff.mp edge).2)
  have frMo : Forward (((M(η,"fr") ;ᵣ M(η,"mo")).eval η id).guard η.active) := forwardSeq (frForward h) (moForward h)
  have psc : Forward ((matrix η "psc").guard η.active) := fun edge => (noPsc h ((Bool.and_eq_true_iff.mp edge).2)).elim
  have thin : Forward (sbRf η) := by
    intro a b edge
    obtain ⟨aa,ab,sb | rf⟩ := (SimpleExpr.guarded_eval_iff (M(η,"sb") |ᵣ P .rf) η id a b).mp edge
    · exact sbForward h sb
    · exact h.rf aa ab rf
  rw [irreflexive coh, irreflexive eco, irreflexive frMo, acyclic psc, acyclic thin]

theorem hbOfSbProof {a b : Fin n} (aa : η.active a = true) (ab : η.active b = true)
    (sb : (matrix η "sb").Holds a b) : (matrix η "hb").Holds a b := by
  change ((Expr.plus (M(η,"sb") |ᵣ M(η,"sw"))).evalBinding η id).Holds a b
  exact (Expr.evalBinding_iff ..).mpr ⟨rfl,rfl,.single ⟨aa,ab,Or.inl sb⟩⟩

theorem raceEmptyProof (ordered : ∀ {a b}, η.active a = true → η.active b = true → η.rel .ext a b = true →
    (matrix η "hb").Holds a b ∨ (matrix η "hb").Holds b a) : matrix η "race" = fun _ _ => false := by
  funext a b
  apply Bool.eq_false_iff.mpr
  intro edge
  let e : Expr (Matrix n) := .simple (P .ext &ᵣ (((M(η,"conflict") ∖ᵣ M(η,"hb")) ∖ᵣ .inv (M(η,"hb"))) ∖ᵣ (S .a ×ᵣ S .a)))
  change (e.evalBinding η id).Holds a b at edge
  obtain ⟨aa,ab,ext,⟨⟨_,noHb⟩,noInv⟩,_⟩ := ((Expr.evalBinding_iff ..).mp edge).2.2
  exact (ordered aa ab ext).elim noHb noInv

theorem acceptsRaceFreeProof (h : ForwardInputs η)
    (ordered : ∀ {a b}, η.active a = true → η.active b = true → η.rel .ext a b = true →
      (matrix η "hb").Holds a b ∨ (matrix η "hb").Holds b a) :
    ∃ r, program.run η = .ok r ∧ r.consistent = true ∧ r.ub = [("race",[])] := by
  have runs : ∃ r, program.run η = .ok r := ⟨_,rfl⟩
  obtain ⟨r,run⟩ := runs
  have checks := congrArg (Except.map (fun v : Report n => v.checks.map Prod.snd)) run
  change program.evalChecks η = .ok (r.checks.map Prod.snd) at checks
  have ub := congrArg (Except.map (fun v : Report n => v.ub)) run
  change Except.ok [("race",η.observe (matrix η "race"))] = .ok r.ub at ub
  refine ⟨r,run,?_,?_⟩
  · have eq := Except.ok.inj (checks.symm.trans (acceptsForwardProof h))
    change r.checks.all (id ∘ Prod.snd) = true
    rw [← List.all_map,eq]
    rfl
  · rw [← Except.ok.inj ub,raceEmptyProof ordered]
    simp [Env.observe]

end Silmaril.Cerberus.Bmc.Cat.RC11
