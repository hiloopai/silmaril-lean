module

public import Silmaril.Calculi.MLIRSSA.Defs

public section

namespace Silmaril.Proofs.MLIRSSA

open Silmaril.MLIRSSA MLIR.Institution
open Isotope (Value)
open Isotope.LetIter.Semantics (Eval InstrDeterministic)
open Calculi.SSABridge (Op toIter toRegion_eval_iff)

variable {α : Type}

theorem pack_injective : {n : Nat} → Function.Injective (@pack α n)
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | 1, _, _, h => funext fun i => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, _, _, h => by
      obtain ⟨h₀, ht⟩ := Value.pair.inj h
      exact funext fun i => Fin.cases h₀ (congrFun (pack_injective ht)) i

variable {S : MLIR.Institution.Signature false} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} {s : S.Ty}

theorem encode_injective (M : Model S) : Function.Injective (encode (Γ := Γ) M) := by
  intro x y h
  funext i
  have he := Value.atom.inj (congrFun (pack_injective h) i)
  exact eq_of_heq (Sigma.mk.inj he).2

theorem deterministic (M : Model S) : InstrDeterministic (instr M) := by
  intro f x _ y _ z _ hy hz
  cases f with
  | imp f => exact Empty.elim f
  | pure o =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    cases encode_injective M (ha.symm.trans hb)
    exact ⟨rfl, rfl⟩

variable {X : SSA.Sig} {Ξ : SSA.Ctx X}
  {step : Op X → Value α → Unit → Value α → Unit → Prop}
  {ρ : Isotope.LetIter.Semantics.BoundEnv α Ξ.length}

theorem returns_gather : {k : Nat} → (A : Fin k → X.Base) →
    (t : (i : Fin k) → SSA.Tm X .pure Ξ (.base (A i))) → (v : Fin k → Value α) →
    (∀ i, Returns step ρ (t i) (v i)) → Returns step ρ (gather A t) (pack v)
  | 0, _, _, _, _ => .unit
  | 1, _, _, _, h => h 0
  | _ + 2, A, t, v, h =>
    .pair (h 0) (returns_gather (fun i => A i.succ) (fun i => t i.succ)
      (fun i => v i.succ) (fun i => h i.succ))

theorem returns_select : {k : Nat} → (A : Fin k → X.Base) →
    (t : SSA.Tm X .pure Ξ (packet A)) → (v : Fin k → Value α) →
    Returns step ρ t (pack v) → (i : Fin k) → Returns step ρ (select A t i) (v i)
  | 0, _, _, _, _, i => Fin.elim0 i
  | 1, _, _, _, h, i => Fin.cases h (fun j => Fin.elim0 j) i
  | _ + 2, A, t, v, h, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Eval.let₂ h .bv
    · exact returns_select (fun k => A k.succ) (.letpair t (.var .z))
        (fun k => v k.succ) (Eval.let₂ h .bv) j

theorem returns_term (M : Model S) (t : Term S Γ s) (env : Assignment M.carrier Γ) :
    Returns (instr M) (fun _ => encode M env) (term t) (.atom ⟨s, t.denote M env⟩) := by
  induction t with
  | @var n Γ i =>
    exact returns_select (X := sig S) (Ξ := [packet Γ]) (step := instr M)
      (ρ := fun _ => encode M env) Γ
      (.var .z) (fun j => .atom ⟨Γ j, env j⟩) Eval.bv i
  | @app n Γ a p o args bodies i ih _ =>
    let vals := fun j => (args j).denote M env
    have hs : instr M (.pure ⟨o⟩) (encode M vals) ()
        (encode M (M.op o vals (fun r ps j => (bodies r j).denote M ps))) () := by
      refine ⟨vals, rfl, ?_⟩
      congr 2
      exact funext fun r => Fin.elim0 r
    let result := M.op o vals (fun r ps j => (bodies r j).denote M ps)
    exact returns_select (X := sig S) (Ξ := [packet Γ]) (step := instr M)
      (ρ := fun _ => encode M env) p.result
      (.pop (S := sig S) ⟨o⟩
        (gather (X := sig S) (Ξ := [packet Γ]) p.operand (fun j => term (args j))))
      (fun j => .atom ⟨p.result j, result j⟩)
      (Eval.op (returns_gather _ _ _ (fun j => ih j env)) hs) i

theorem block_eval_iff (M : Model S) (b : Block S Γ Δ) (env : Assignment M.carrier Γ)
    (v : Value (Atom M)) :
    Returns (instr M) (fun _ => encode M env) (block b) v ↔
      v = encode M (fun i => (b i).denote M env) := by
  have h := returns_gather Δ (fun i => term (b i)) _ (fun i => returns_term M (b i) env)
  exact ⟨fun hv => (Eval.deterministic (deterministic M) hv h).1, fun e => e.symm ▸ h⟩

theorem region_eval_iff (M : Model S) (b : Block S Γ Δ) (env : Assignment M.carrier Γ)
    (l : Nat) (v : Value (Atom M)) :
    exits M Γ (region b) env l v ↔ l = 0 ∧ v = encode M (fun i => (b i).denote M env) := by
  unfold exits region
  rw [toRegion_eval_iff (block b) (bound := fun _ => encode M env) (fun _ => rfl)]
  exact and_congr_right fun _ => block_eval_iff M b env v

theorem region_agree (M : Model S) (a b : Block S Γ Δ) :
    exits M Γ (region a) = exits M Γ (region b) ↔
      ∀ env i, (a i).denote M env = (b i).denote M env := by
  constructor
  · intro h env
    have ha := (region_eval_iff M a env 0 _).2 ⟨rfl, rfl⟩
    rw [h, region_eval_iff] at ha
    exact congrFun (encode_injective M ha.2)
  · intro h
    funext env l v
    simp only [region_eval_iff, h]

theorem region_injective : Function.Injective (region (S := S) (Γ := Γ) (Δ := Δ)) := by
  intro a b h
  have he := (region_agree (termModel S Γ) a b).1 (congrArg _ h) Term.var
  exact funext fun i => (reify _).symm.trans ((he i).trans (reify _))

end Silmaril.Proofs.MLIRSSA
