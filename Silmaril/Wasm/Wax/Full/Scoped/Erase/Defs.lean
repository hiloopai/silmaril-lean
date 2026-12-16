module

public import Silmaril.Wasm.Wax.Full.Scoped.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

/-! Embed the fragment in the full AST with explicit signatures and canonical names.
This projection does not inspect the compiled Core term. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Scoped

open Validation.Intrinsic.Numeric Decompile Decompile.Convert

mutual

def Expr.erase {C ts} : Expr C ts → Instr Loc
  | .get r => mk (.get (ident (localName r.index.toNat)))
  | .call _ r args => mk (.call (mk (.get (ident (funcName r.index.toNat)))) args.erase)
  | .ite (t := t) c a b =>
    mk (.if_ none ⟨[], [numType t]⟩ c.erase (L [a.erase]) (some (L [b.erase])))

def Args.erase {C ts} : Args C ts → List (Instr Loc)
  | .nil => []
  | .cons a rest => a.erase :: rest.erase

end

def Body.erase {C ts} : Body C ts → List (Instr Loc)
  | .result e => [e.erase]
  | .set r e rest => Param.setWax r.index.toNat e.erase :: rest.erase

def signature (s : Signature) (named : Bool) : Full.FuncType :=
  let params := if named then
    (s.params.map numType).zipIdx.map fun (t, i) => L (some (ident (localName i)), t)
  else
    s.params.map fun t => L (none, numType t)
  ⟨params, s.results.map numType⟩

def typeDecl (s : Signature) (i : Nat) : Located (ModuleField Loc) :=
  L (.type_ [L (ident (typeName i), ⟨.func (signature s false), none, true, none, none⟩)])

/-- Reuse the decompiler's stable per-target projection on declarations alone.
An out-of-range position must not wrap around to another export target. -/
def attributes (h : Header) (i : Nat) : List Attribute :=
  if i < 2 ^ 32 then exportAttrs (h.sections.assemble []) (.func ⟨idx i⟩) else []

def importDecl (h : Header) (im : Incoming h.table) (i : Nat) : Located (ModuleField Loc) :=
  let decl : ImportDecl := ⟨ident (funcName i),
    .func (some (ident (typeName im.slot.ref.index.toNat))) none false,
    stringAttr "import" im.name :: attributes h i⟩
  L (.import_ (L im.provider.toUTF8.toList) (L decl))

def Function.erase {h d} (f : Function h d) (i : Nat) : Located (ModuleField Loc) :=
  let decls := Param.declsOf d.sig.params.length f.locals
  L (.func (ident (funcName i)) (some (ident (typeName d.ref.index.toNat)))
    (some (signature d.sig true)) (none, decls ++ f.body.erase) (attributes h i))

def Functions.erase {h ds} : Functions h ds → Nat → Full.Module Loc
  | .nil, _ => []
  | .cons f fs, i => f.erase i :: fs.erase (i + 1)

def Module.erase {h} (m : Module h) : Full.Module Loc :=
  h.table.zipIdx.map (fun (s, i) => typeDecl s i) ++
  h.imports.zipIdx.map (fun (im, i) => importDecl h im i) ++
  m.funcs.erase h.imports.length

end Silmaril.Wasm.Wax.Full.Scoped
