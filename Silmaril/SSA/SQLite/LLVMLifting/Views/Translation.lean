module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Thms

/-! # Completing the SQLite λ_iter translation with a deterministic mask

The shared scalar alphabet has add but no bitwise AND. Specialize the
existing request/expansion mechanism. The one extra request always
expands to a pure result, without a handler, memory or external calls.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open SimpleProfiles (Tree literal binary acyclic)
open SQLite.CallsABI.Nominal (Dialect View PtrContext)

def and32 : SimpleProfiles.Dialect := ⟨Unit, fun _ => ⟨[.i32, .i32], some .i32⟩⟩

def and32Impl (op : and32.Op) (a : (and32.sig op).Args) :
    Tree SimpleProfiles.scalar (and32.sig op).Ret :=
  .done ((show BitVec 32 from a.1) &&& (show BitVec 32 from a.2.1))

/-- Bind %2 to the modular sum. The request for %3 masks that sum.
LLVM's no-signed-wrap condition guards the use of the result. -/
def roundupBody : SimpleProfiles.Body and32 .imp Body.roundup.sig where
  term := .let_ (binary (t := .i32) (by decide) .addi (.var .z) (literal .i32 7#32))
    (.eop (S := and32.ssa) () (.pair (.var .z) (.pair (literal .i32 0xfffffff8#32) .unit)))
  finite := by simp [acyclic, binary, literal]

theorem roundup_tree (x : BitVec 32) :
    (roundupBody.tree (x, ())).expand and32Impl =
      Tree.done ((x + 7#32) &&& 0xfffffff8#32) := rfl

/-- A common profile program, or the typed mask body with its fixed
implementation. No arbitrary implementation is accepted. -/
inductive Translation (env : CallsABI.Env) : Body → Type
  | shared {b : Body} (program : Program b env) : Translation env b
  | roundup : Translation env .roundup

def Translation.tree {env : CallsABI.Env} {b : Body} :
    Translation env b → b.sig.Args → Tree (b.kind.dialect env) b.sig.Ret
  | .shared program, a => program.target.tree a
  | .roundup, a => (roundupBody.tree a).expand and32Impl

theorem Translation.agrees {env : CallsABI.Env} {b : Body} (t : Translation env b)
    (permit : b.Permitted env) (a : b.sig.Args) : t.tree a = b.lower env permit a := by
  cases t
  · rename_i p; exact p.agrees a
  · rfl

variable {f : Fixture} {text : String} {d : Dialect}

def Binding.translate? (r : Binding f text d) (v : View) :
    Option (Translation (v.body d.body).eraseEnv f.body) :=
  if h : f.body = .roundup then some (h.symm ▸ .roundup)
  else (r.compile? v).map Translation.shared

/-- Rewrite a checked invocation to the λ_iter translation in either view. -/
theorem Invocation.translated {Id W E : Type} {r : Binding f text d} {v : View}
    {a : (v.body d.body).self.sig.Args} {ctx : PtrContext Id} {ps : Pointers Id}
    (i : Invocation r v a ctx ps) (t : Translation (v.body d.body).eraseEnv f.body)
    (g : SimpleProfiles.Grants) (h : SimpleProfiles.Heap) (m : CallsABI.Model W E) :
    f.body.eval (span ctx ps.src) (span ctx ps.dst) g h m (r.args v a) =
      f.body.kind.observe g h m (t.tree (r.args v a)) := by
  rw [t.agrees i.rewrite.permitted]
  exact i.rewrite.correct g h m

theorem catalog_translated (v : View) :
    Examples.catalog.all (fun f =>
      ((check? f f.emitted (required f)).bind (·.translate? v)).isSome) = true := by
  cases v <;> decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Views
