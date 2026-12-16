module

public import Silmaril.Compiler.C.CLifting.Wrapper
import Silmaril.Proofs.Compiler.C.CLifting.Wrapper
import Silmaril.Proofs.Compiler.C.CLifting.Leaves
public import Silmaril.Compiler.C.CLifting.Signatures

public section
namespace Silmaril.Proofs.Compiler.C.CLifting

open Silmaril.Cerberus Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.CLifting

theorem queryCertificate (q : Query) :
    q.sym.description = .id q.name ∧ ∃ c : Constant q.prog q.sym, c.bits = q.bits := by
  cases q <;> refine' ⟨rfl, ⟨_, _, _, ?_, ?_, ?_, ⟨?_, _, ?_, ?_⟩, ⟨⟨_, ?_⟩, ?_⟩⟩, rfl⟩
  all_goals try first | rfl | (simp [Query.prog, C2.prepare, Query.sym, entry, Query.ail]; rfl)

private def firstFormal (a : Ail.TypedProgram) :=
  (a.2.functionDefinitions.head?.bind fun t => t.2.params.head?).getD (entry a)

set_option maxRecDepth 4000 in
theorem lengthCertificate : lengthSym.description = .id "sqlite3_str_length" ∧
    ∃ c : Getter lengthProg lengthSym, c.offset = 24 := by
  refine' ⟨rfl, ⟨24, _, firstFormal lengthAil, _, _, ?_, ⟨?_, ?_, ?_⟩,
    ⟨?_, _, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · simp [lengthProg, C2.prepare, lengthSym, entry, lengthAil]; rfl
  all_goals try rfl
  · change ((∅ : Std.HashMap Nat CType).insert 7 _).contains 7 && !(∅ : Std.HashSet Nat).contains 7
    simp
  · refine' ⟨_, _, _, _, _, ?_, ⟨?_, _, ?_, ?_⟩, ?_,
      ⟨_, _, ?_, ⟨?_, _, ?_, ?_⟩, ?layout⟩, ?_, ?_, ⟨⟨_, ?_⟩, ?_⟩⟩
    all_goals try rfl
    case layout =>
      change (match ((((_ : Std.HashMap (Nat × String) (Nat × Ctype)).insert
        (3, "nChar") _).insert (3, "accError") _).insert (3, "printfFlags") _)[(3, "nChar")]?
        with | some v => Except.ok v | none => Except.error (C0.Stop.unsupported _)) = _
      simp only [Std.HashMap.getElem?_insert]
      rfl
    rfl


set_option maxRecDepth 6000 in
theorem enterTypedCertificate : enterSym.description = .id "pthreadMutexEnter" ∧
    ∃ c : LockWrapper mutexProg enterSym, c.target = lockSym ∧ Signatures.lockTypes c := by
  refine' ⟨rfl, ⟨_, firstFormal mutexAil, _, lockSym, _, ?lookup,
    ⟨?_, ?_, ?reg⟩, ?_, ?name, ⟨_, ?proto⟩, ?member, ?block⟩, rfl, ?tags⟩
  case lookup => simp [mutexProg, C2.prepare, enterSym, entry, mutexAil]; rfl
  case reg =>
    change ((∅ : Std.HashMap Nat CType).insert 10 _).contains 10 && !(∅ : Std.HashSet Nat).contains 10
    simp
  case name =>
    change (((∅ : Std.HashMap Nat String).insert 9 _).insert 11 _)[9]? = _
    simp only [Std.HashMap.getElem?_insert]
    rfl
  case proto =>
    change (((∅ : Std.HashMap Nat (List CType)).insert 9 _).insert 11 _)[9]? = _
    simp only [Std.HashMap.getElem?_insert]
    rfl
  case block =>
    refine' ⟨_, _, _, _, _, _, ?_, ?_, ⟨⟨_, _, _, ?_, ⟨⟨_, ?_⟩, ?_⟩⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rfl
  all_goals try rfl
  case member =>
    refine' ⟨_, _, ?_, ⟨_, _, ?_, ⟨?_, _, ?_, ?_⟩, ?layout⟩, ?_⟩
    all_goals try rfl
    case layout =>
      repeat' first | rfl |
       (change (match ((_ : Std.HashMap (Nat × String) (Nat × Ctype)).insert
        _ _)[(1, "mutex")]? with
        | some v => Except.ok v | none => Except.error (C0.Stop.unsupported _)) = _
        simp only [Std.HashMap.getElem?_insert])

  case tags => exact ⟨rfl, _, rfl, rfl⟩

theorem queryCall (q : Query) (k : Nat) (env : C1.Env) :
    C2.callFn q.prog (k+6) q.sym [] env = .ok (.scalar q.bits.toInt, env) := by
  obtain ⟨_, c, bits⟩ := queryCertificate q
  simpa [Constant.lower, Silmaril.SSA.SimpleProfiles.Tree.value, bits] using constant c k env

open Silmaril.SSA.SimpleProfiles

theorem lengthCall (k : Nat) (env : C1.Env) (G : Grants) (h : Heap) (p : BitVec 64)
    (agree : SameField env.mem G h p 24) :
    ∃ r : BitVec 32, (sqlite3_str_length p).runMem G h = some (r, h) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar r.toInt, env) := by
  obtain ⟨_, c, off⟩ := lengthCertificate
  simpa only [Getter.lower, off, sqlite3_str_length] using
    lowerGetter c k env G h p (by rwa [off])

theorem enterUnsupported (k : Nat) (env : C1.Env) (p : BitVec 64) :
    C2.callFn mutexProg (k+14) enterSym [.scalar p.toNat] env =
      .error (.unsupported "call of the external function pthread_mutex_lock") := by
  obtain ⟨_, c, target, _⟩ := enterTypedCertificate
  have unknown : mutexProg.funcs[c.target.number]? = none := by
    rw [target]
    change ((∅ : Std.HashMap Nat C1.FunDef).insert 11 _)[9]? = none
    simp
  rw [factor c, C2.callFn, unknown]
  have name : "pthread_mutex_lock".startsWith "__builtin_" = false := by
    rw [String.startsWith_string_eq_false_iff]
    decide +kernel
  simp only [C1.Prog.name, c.symbol, Option.getD_some, name]
  rfl

open Silmaril.SSA.SQLite.CallsABI.Nominal in
theorem mutexAddress_of_within {Id : Type} {x : Location Id} {live : Id → Option Block}
    {block : Block} (root : x.within live block Examples.sqliteMutexLayout.extent) :
    MutexAddress (x.pointer block "sqlite3_mutex").bits := by
  have addr := (member_within "sqlite3_mutex" root Examples.mutex_layout.2).2.2
  change (x.pointer block "sqlite3_mutex").bits.toNat = x.address block at addr
  obtain ⟨_, pos, last, room, align⟩ := root
  change x.offset + 40 ≤ block.size at room
  change 8 ∣ x.address block at align
  unfold MutexAddress
  erw [addr]
  refine ⟨?_, Nat.mod_eq_zero_of_dvd align, ?_⟩
  · intro hz
    erw [hz] at addr
    change 0 = block.base + x.offset at addr
    omega
  · unfold Location.address
    omega

end Silmaril.Proofs.Compiler.C.CLifting
