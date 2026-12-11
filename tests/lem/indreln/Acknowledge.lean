module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
meta import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
meta import Silmaril.Logic.Lem.Directives.Linker.Agreement
meta import Lean.Util.CollectAxioms

/-! # Recognize the unconditional Thread acknowledgement in a linked block -/

@[expose] public section
namespace PPCRules.Acknowledge
open Silmaril.Logic.Lem Core Indreln Elaboration

def key := ["MachineDefThreadSubsystem", "accept_sync_barrier_ack_cand"]
abbrev scheme : Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) .bool)⟩

variable {w : World} {n d m : Nat} {Γ : Ctx n d}

def call (c : w.frag.Const scheme) (i j : Fin d) : Term w.frag Γ .bool :=
  .app (.app (.global ⟨scheme, c, fun k => if k.val = 0 then Γ i else Γ j⟩) (.var i)) (.var j)

/-- Check the saved body, canonical symbol, type instantiation and
operand positions. The result covers every input, including higher
order ones. No computation of the state update is needed. -/
def guard? (i j : Fin d) (t : Term w.frag Γ .bool) :
    Option (PLift (letI := w.types; ∀ δ ρ, t.eval w.runtime δ ρ = true)) := do
  let _ := w.types
  let ⟨s, c, _, body, agrees⟩ ← w.bodyAt key
  if eq : s = scheme then
    let u : Body w.frag scheme := eq ▸ body
    let v : w.frag.Const scheme := eq ▸ c
    let bodyEq ← Directives.Linker.compareBodies u (.lam (.lam (.bool true)))
    let testEq ← Directives.Linker.sameSyntaxWith w.symbolEq t.erase (call (Γ := Γ) v i j).erase
    return ⟨by
      intro δ ρ
      rw [Term.erase_injective testEq.down]
      have eval : w.runtime scheme v = u.value w.runtime := by
        cases eq
        exact funext agrees
      rw [bodyEq.down] at eval
      simp only [call, Term.eval, Ref.eval, eval]
      rfl⟩
  else none

variable {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Source.Linked (Source.Adapter.environment s) w s rs rules) (k : Fin rules.length)

def Accepted : Prop :=
  letI := w.types
  ∀ (Y : Model (Source.Adapter.fragment b)), Source.Adapter.Interprets b Y →
    ∀ δ ρ, let x := (b.clauses k).head.fact w.runtime δ ρ
      Binders.applyPred (b.sig x.1).types (Y _ (.rel x.1) δ) x.2 = true

def check? : Option (PLift (Accepted b k)) := do
  let r := b.clauses k
  guard (r.name == "accept_sync_barrier_ack")
  if count : r.locals.arity = 5 then
    match hp : r.premise with
    | .test t =>
      let h ← guard? (w := w) ⟨2, by omega⟩ ⟨3, by omega⟩ t
      return ⟨by
        let _ := w.types
        intro Y hY δ ρ
        dsimp only
        rw [hY.1, ← Compile.value_eq, Compile.eval_declaration]
        apply b.block.closed_denotes w.runtime δ r (List.mem_ofFn.mpr ⟨k, rfl⟩) ρ
        rw [hp]
        exact h.down δ ρ⟩
    | _ => none
  else none

/-- All parameter and local carriers are pointed. Success therefore
yields an actual accepted tuple, as well as the universal head law. -/
theorem nonempty (checked : (check? b k).isSome)
    {Y : @Model w.types (Source.Adapter.fragment b)} (hi : Source.Adapter.Interprets b Y)
    (δ : TyEnv b.ps.length) :
    letI := w.types
    ∃ xs, Binders.applyPred (b.sig (b.clauses k).head.rel).types
      (Y _ (.rel (b.clauses k).head.rel) δ) xs = true := by
  let _ := w.types
  let ρ : Env δ (b.clauses k).locals.types := fun j => (((b.clauses k).locals.types j).denote δ).point
  exact ⟨_, ((check? b k).get checked).down Y hi δ ρ⟩

/-- Verify the acknowledgement in the preceding frame before asking
the original policy to install the unmodified group. -/
def inspect {r D} (hooks : Hooks (some r) D) : Hooks (some r) D :=
  {hooks with installKeys := fun w hr hd s d pub go =>
    if s.path == ["MachineDefThreadSubsystem"] && (d.val matches .relations ..) then
      match Source.Adapter.checkBatch r.target w s d pub (some (fun ps => (go ps).plain)) with
      | .error e => some (.error e)
      | .ok g =>
        let b := g.group.linked
        if h : 2 < g.group.rules.length then
          if (check? b ⟨2, h⟩).isSome then hooks.installKeys w hr hd s d pub go
          else some (reject d.span "different Thread acknowledgement guard")
        else some (reject d.span "missing Thread acknowledgement clause")
    else hooks.installKeys w hr hd s d pub go}

private def fixture (value args : String) : Bool :=
  let text := "let accept_sync_barrier_ack_cand t br = " ++ value ++ "
    indreln [P : bool -> bool -> bool -> bool -> bool -> bool]
      fetch : forall x. x ==> P x x x x x
      and commit : forall x. x ==> P x x x x x
      and accept_sync_barrier_ack : forall m program t br ist.
        accept_sync_barrier_ack_cand " ++ args ++ " ==> P m program t br ist"
  let h := Source.Adapter.hooks .isabelle TypeModel.unit
  (linkSourcesWith _ _ (inspect h) [("machineDefThreadSubsystem.lem", text)]).toOption.isSome

-- A constant body makes the two argument orders observationally
-- equivalent. The certificate must still distinguish the original.
#guard fixture "true" "t br" && !fixture "true" "br t" && !fixture "false" "t br"

run_elab do
  for n in [``check?, ``nonempty, ``inspect] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end PPCRules.Acknowledge
