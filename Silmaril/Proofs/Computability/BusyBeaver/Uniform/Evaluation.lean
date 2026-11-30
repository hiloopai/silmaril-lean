module

public import Silmaril.Computability.BusyBeaver.Uniform.Defs
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Simulation
import Mathlib.Computability.Primrec.List

public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Turing Primrec

theorem encode_machine (p : Program) : (encode p).machine = p.machine := by
  rcases p with ⟨q, a, ⟨m⟩⟩
  change Machine.mk _ = Machine.mk m
  congr 1
  funext i j
  change Fin (q + 1) at i
  change Fin (a + 1) at j
  have hq : i.val < q + 1 := i.isLt
  have ha : j.val < a + 1 := j.isLt
  simp only [entry, encode, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hq, ha,
    dite_eq_left, Option.getD_some]
  change ((m i j).map _).map _ = m i j
  rcases m i j with _ | ⟨write, dir, target⟩
  · rfl
  cases dir <;> simp [Fin.ofNat, Nat.mod_eq_of_lt write.isLt, Nat.mod_eq_of_lt target.isLt]

theorem decode_encode (p : Program) : (encode p).decode = p :=
  congrArg (fun m => Program.mk p.maxState p.maxSymbol m) (encode_machine p)

private theorem entry_prim (α : Type) [Primcodable α] {p : α → TableCode}
    {q a : α → Nat} (hp : Primrec p) (hq : Primrec q) (ha : Primrec a) :
    Primrec fun v => (p v).entry (q v) (a v) :=
  (list_getD none).comp ((list_getD []).comp (snd.comp (snd.comp hp)) hq) ha

private theorem range_eq_ofFn (n : Nat) :
    List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · intros
    simp

theorem normalize_prim : Primrec TableCode.normalize := by
  let cell := fun (p : TableCode) q a =>
    (p.entry q a).map fun (w, d, t) => (w % (p.2.1 + 1), d, t % (p.1 + 1))
  have hcell : Primrec₂ fun (v : TableCode × Nat) (a : Nat) => cell v.1 v.2 a := by
    have p : Primrec fun v : (TableCode × Nat) × Nat => v.1.1 := fst.comp fst
    have q : Primrec fun v : (TableCode × Nat) × Nat => v.1.2 := snd.comp fst
    have base : Primrec fun v : ((TableCode × Nat) × Nat) × InstructionCode => v.1.1.1 :=
      p.comp fst
    have write := nat_mod.comp (fst.comp snd) (succ.comp (fst.comp (snd.comp base)))
    have target := nat_mod.comp (snd.comp (snd.comp snd)) (succ.comp (fst.comp base))
    exact (entry_prim _ p q snd).option_map (write.pair ((fst.comp (snd.comp snd)).pair target)).to₂
  have hrows : Primrec₂ fun (p : TableCode) q =>
      (List.range (p.2.1 + 1)).map (cell p q) :=
    list_map (list_range.comp (succ.comp (fst.comp (snd.comp fst)))) hcell
  have htable : Primrec fun (p : TableCode) =>
      (p.1, p.2.1, (List.range (p.1 + 1)).map fun q =>
        (List.range (p.2.1 + 1)).map (cell p q)) :=
    fst.pair ((fst.comp snd).pair (list_map (list_range.comp (succ.comp fst)) hrows))
  apply htable.of_eq
  intro p
  change (_, _, _) = (p.1, p.2.1, _)
  apply congrArg (fun rows => (p.1, p.2.1, rows))
  simp only [range_eq_ofFn, List.map_ofFn]
  apply congrArg (List.ofFn : (Fin (p.1 + 1) → List (Option InstructionCode)) → _)
  funext q
  apply congrArg (List.ofFn : (Fin (p.2.1 + 1) → Option InstructionCode) → _)
  funext a
  change cell p q.val a.val = ((p.machine.transition q a).map fun i => _)
  change (p.entry q.val a.val).map _ = ((p.entry q.val a.val).map _).map _
  rcases p.entry q.val a.val with _ | ⟨w, d, t⟩
  · rfl
  cases d <;> rfl

private theorem list_headD_zero : Primrec (fun l : List Nat => l.headD 0) :=
  list_headI.of_eq fun l => by cases l <;> rfl

private theorem advance_prim : Primrec fun x : (TableCode × Cfg) × InstructionCode =>
    x.1.1.advance x.1.2 x.2 := by
  have p : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.1.1 := fst.comp fst
  have c : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.1.2 := snd.comp fst
  have w : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.2.1 % (x.1.1.2.1 + 1) :=
    nat_mod.comp (fst.comp snd) (succ.comp (fst.comp (snd.comp p)))
  have q : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.2.2.2 % (x.1.1.1 + 1) :=
    nat_mod.comp (snd.comp (snd.comp snd)) (succ.comp (fst.comp p))
  have l : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.1.2.2.1 :=
    fst.comp (snd.comp c)
  have r : Primrec fun x : (TableCode × Cfg) × InstructionCode => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp c))
  exact (fst.comp (snd.comp snd)).cond
    (q.pair ((list_cons.comp w l).pair ((list_headD_zero.comp r).pair (list_tail.comp r))))
    (q.pair ((list_tail.comp l).pair ((list_headD_zero.comp l).pair (list_cons.comp w r))))

theorem step_prim : Primrec₂ TableCode.step := by
  have q : Primrec fun v : TableCode × Cfg => v.2.1 % (v.1.1 + 1) :=
    nat_mod.comp (fst.comp snd) (succ.comp (fst.comp fst))
  have a : Primrec fun v : TableCode × Cfg => v.2.2.2.1 % (v.1.2.1 + 1) :=
    nat_mod.comp (fst.comp (snd.comp (snd.comp snd))) (succ.comp (fst.comp (snd.comp fst)))
  exact (entry_prim _ fst q a).option_map advance_prim.to₂

theorem boundedRun_prim : Primrec₂ fun (p : TableCode) (fuel : Nat) =>
    p.runFrom (init 0 []) fuel := by
  have h : Primrec₂ fun (p : TableCode) (s : Nat × Option Cfg) => s.2.bind p.step :=
    (snd.comp snd).option_bind (step_prim.comp (fst.comp fst) snd)
  apply (Primrec.nat_rec (.const (some (init 0 []))) h).of_eq
  intro p fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [runFrom, ← ih]

theorem evaluate_partrec : Partrec TableCode.evaluate := by
  unfold evaluate
  apply Partrec.rfindOpt
  exact ((option_isSome.comp boundedRun_prim).cond (.const none)
    (option_some.comp snd)).to₂.to_comp

private theorem modSymbol (n k : Nat) : Fin.ofNat (k + 1) (n % (k + 1)) = Fin.ofNat (k + 1) n :=
  Fin.ext (Nat.mod_mod _ _)

private theorem view_step (p : TableCode) (c : Cfg) (z : Int) :
    (p.step c).map (p.view) = (p.machine.step ⟨(p.view c).1, z, (p.view c).2⟩).map
      (fun c => (c.state, c.tape)) := by
  rcases c with ⟨q, l, a, r⟩
  change ((p.entry (q % (p.1 + 1)) (a % (p.2.1 + 1))).map _).map _ =
    (((p.entry (q % (p.1 + 1)) (a % (p.2.1 + 1))).map _).map _).map _
  rcases p.entry (q % (p.1 + 1)) (a % (p.2.1 + 1)) with _ | ⟨w, d, t⟩
  · rfl
  cases d <;> cases l <;> cases r <;>
    dsimp only [advance, view, Option.map, Prod.fst, Prod.snd, _root_.cond, Tape.write, Tape.move,
      List.map, List.headD, List.tail] <;>
    simp only [ListBlank.cons_mk, modSymbol] <;> rfl

theorem runFrom_view (p : TableCode) (c : Cfg)
    (d : Config (Fin (p.1 + 1)) (Fin (p.2.1 + 1))) (h : p.view c = (d.state, d.tape))
    (fuel : Nat) :
    (p.runFrom c fuel).map p.view = (p.machine.runFrom fuel d).map (fun c => (c.state, c.tape)) := by
  induction fuel with
  | zero => exact congrArg some h
  | succ fuel ih =>
    rw [runFrom, Machine.runFrom_succ_last]
    rcases hp : p.runFrom c fuel with _ | a <;>
      rcases hd : p.machine.runFrom fuel d with _ | b
    · rfl
    · simp only [hp, hd, Option.map_none, Option.map_some, reduceCtorEq] at ih
    · simp only [hp, hd, Option.map_none, Option.map_some, reduceCtorEq] at ih
    · have hv : p.view a = (b.state, b.tape) := by
        simpa only [hp, hd, Option.map_some, Option.some.injEq] using ih
      have hb : (⟨(p.view a).1, b.head, (p.view a).2⟩ :
          Config (Fin (p.1 + 1)) (Fin (p.2.1 + 1))) = b := by
        rw [hv]
      simpa only [hp, hd, Option.bind_some, hb] using view_step p a b.head

theorem runFrom_none (p : TableCode) (c : Cfg)
    (d : Config (Fin (p.1 + 1)) (Fin (p.2.1 + 1))) (h : p.view c = (d.state, d.tape))
    (fuel : Nat) :
    p.runFrom c fuel = none ↔ p.machine.runFrom fuel d = none := by
  have e := congrArg Option.isNone (runFrom_view p c d h fuel)
  cases ea : p.runFrom c fuel <;> cases eb : p.machine.runFrom fuel d <;> simp_all

theorem halts_iff_blocked (p : TableCode) :
    p.Halts ↔ ∃ n, p.runFrom (init 0 []) n = none := by
  change (p.machine.haltTimeFrom Machine.initial).Dom ↔ _
  rw [Composition.Proofs.haltTimeFrom_dom_iff_runFrom_none]
  exact exists_congr fun n => (runFrom_none p (init 0 []) Machine.initial rfl n).symm

theorem evaluate_dom (p : TableCode) : p.evaluate.Dom ↔ p.Halts := by
  rw [evaluate, Nat.rfindOpt_dom, halts_iff_blocked]
  apply exists_congr
  intro n
  cases p.runFrom (init 0 []) n <;> simp

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
