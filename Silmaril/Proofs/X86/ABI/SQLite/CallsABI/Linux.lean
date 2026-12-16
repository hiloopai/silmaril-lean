module

public import Silmaril.X86.ABI.SQLite.CallsABI.Linux

public section
namespace Silmaril.Proofs.X86.ABI.SQLite.CallsABI

open Silmaril.SSA.SQLite.CallsABI Silmaril.SSA.SQLite.CallsABI.X64
open Silmaril.X86 (Word State Reg)
open Silmaril.X86.ABI

private theorem read_words (ts : List Ty) (a : Vals ts) (words : Nat → Word)
    (eq : ∀ i, i < ts.length → words i = packWords ts a i) :
    readWords ts words = a := by
  induction ts generalizing words with
  | nil => cases a; rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := a
    have first : words 0 = x.setWidth 64 := eq 0 (by simp)
    have width : t.width ≤ 64 := by cases t <;> decide
    have rest := ih xs (fun i => words (i + 1)) (fun i h => eq (i+1) (by simpa using h))
    simp only [readWords, first, BitVec.setWidth_setWidth_of_le _ width, BitVec.setWidth_eq, rest]
    rfl

theorem packet_roundtrip (s : Linux.Signature) (ts : List Ty) (a : Vals ts)
    (fits : ts.length ≤ 6) : packetArgs ts (packet s ts a) = a := by
  apply read_words
  intro i hi
  simp [Nat.lt_of_lt_of_le hi fits, packet]

theorem observe_installed {env : Env} (site : Site env) (s : Linux.Signature)
    (selected : Linux.select .syscall s.eax = some s) (shape : linuxDecl? s = some site.decl)
    (a : site.decl.sig.Args) (before after : State)
    (ok : resumed (Linux.install .syscall (packet s site.decl.sig.params a) before) after) :
    observeLinux? site (Linux.install .syscall (packet s site.decl.sig.params a) before) after =
      some (a, wordRet site.decl.sig.result (after.read .rax)) := by
  have fits : site.decl.sig.params.length ≤ 6 := by
    have h := site.allowed.1
    unfold Decl.supported at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have eax : (packet s site.decl.sig.params a).eax = s.eax := by
    unfold Linux.RawEntry.eax packet
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  simp [observeLinux?, eax, selected, shape, ok, packet_roundtrip _ _ _ fits]

theorem linux_saved (reg : Reg) :
    reg ∈ linuxSaved ↔ clobber .linux64 reg = false := by
  cases reg <;> decide +kernel

theorem linux_selected {env : Env} (site : Site env) {before after : State}
    {a : site.decl.sig.Args} {r : site.decl.sig.Ret}
    (ok : observeLinux? site before after = some (a, r)) :
    ∃ s, Linux.select .syscall (Linux.observe .syscall before).eax = some s ∧
      linuxDecl? s = some site.decl ∧
      a = packetArgs site.decl.sig.params (Linux.observe .syscall before) ∧
      r = wordRet site.decl.sig.result (after.read .rax) ∧ after.rip = before.rip + 2 ∧
      ∀ reg, clobber .linux64 reg = false → after.read reg = before.read reg := by
  cases h : Linux.select .syscall (Linux.observe .syscall before).eax with
  | none => simp [observeLinux?, h] at ok
  | some s =>
    simp [observeLinux?, h, resumed, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨matchSig, pc, saved⟩, args, ret⟩ := ok
    exact ⟨s, rfl, matchSig, args.symm, ret.symm, pc,
      fun reg nr => saved reg ((linux_saved reg).2 nr)⟩

theorem linux_prototype {s : Linux.Signature} {d : Decl} (ok : linuxDecl? s = some d) :
    s.mode = .native ∧ s.availability = .vector ∧ s.flow = .ordinary ∧
      d.target = .syscall s.number ∧ d.abi = .linux64 ∧ d.sig.result = some .i64 ∧
      s.prototype.fields.mapM (fun f => wireTy? f.wire) = some d.sig.params := by
  simp [linuxDecl?, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨mode, available, ordinary⟩, _, params, rfl⟩ := ok
  exact ⟨mode, available, ordinary, rfl, rfl, rfl, params⟩

end Silmaril.Proofs.X86.ABI.SQLite.CallsABI
