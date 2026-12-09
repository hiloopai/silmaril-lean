module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Location erasure for the full Wax AST

`relocModule l` replaces every source location in a full Wax module with `l`, and changes
nothing else. Two parsed modules are *equal up to locations* when they agree after
`relocModule l` (for one `l`, equivalently for all). This covers every `Loc` in the AST:

* `Located` wrappers and identifiers (`Ident`, `Label`), including those inside types, hints,
  conditions, catch and handler clauses, data runs and `v128` lanes;
* the `info` of each instruction (`Instr Loc`), and hint spans;
* attribute spans and guards.

It is defined for the whole AST, not only for the Wax Core Fragment.
-/

namespace Silmaril.Wasm.Wax.Full

section
variable (l : Loc)

def relocIdent (x : Ident) : Ident := ⟨x.desc, l⟩

def relocHeapType : HeapType → HeapType
  | .type_ x => .type_ (relocIdent l x)
  | .exact x => .exact (relocIdent l x)
  | h => h

def relocRefType (r : RefType) : RefType := ⟨r.nullable, relocHeapType l r.typ⟩

def relocValType : ValType → ValType
  | .ref r => .ref (relocRefType l r)
  | .alias x => .alias (relocIdent l x)
  | t => t

def relocFuncType (s : FuncType) : FuncType :=
  ⟨s.params.map fun p => ⟨(p.desc.1.map (relocIdent l), relocValType l p.desc.2), l⟩,
   s.results.map (relocValType l)⟩

def relocStorageType : StorageType → StorageType
  | .value t => .value (relocValType l t)
  | s => s

def relocFieldType (f : FieldType) : FieldType := ⟨f.mutable, relocStorageType l f.typ⟩

def relocCompType : CompType → CompType
  | .func s => .func (relocFuncType l s)
  | .struct fs => .struct (fs.map fun f => ⟨(relocIdent l f.desc.1, relocFieldType l f.desc.2), l⟩)
  | .array f => .array (relocFieldType l f)
  | .cont x => .cont (relocIdent l x)

def relocSubType (s : SubType) : SubType :=
  { typ := relocCompType l s.typ, supertype := s.supertype.map (relocIdent l), final := s.final,
    descriptor := s.descriptor.map (relocIdent l), describes := s.describes.map (relocIdent l) }

def relocRecType (r : RecType) : RecType :=
  r.map fun d => ⟨(relocIdent l d.desc.1, relocSubType l d.desc.2), l⟩

mutual
def relocCond : Cond → Cond
  | .var x => .var ⟨x.desc, l⟩
  | .string x => .string ⟨x.desc, l⟩
  | .version a b c => .version a b c
  | .and cs => .and (relocConds cs)
  | .or cs => .or (relocConds cs)
  | .not c => .not (relocCond c)
  | .cmp op a b => .cmp op (relocCond a) (relocCond b)

def relocConds : List Cond → List Cond
  | [] => []
  | c :: cs => relocCond c :: relocConds cs
end

def relocHints (h : Hints) : Hints :=
  { branch := h.branch.map fun x => ⟨x.value, l⟩
    freq := h.freq.map fun x => ⟨x.value, l⟩
    targets := h.targets.map fun x => ⟨x.value.map fun p => (relocIdent l p.1, p.2), l⟩ }

def relocCastType : CastType → CastType
  | .valtype t => .valtype (relocValType l t)
  | .functype n s => .functype n (relocFuncType l s)
  | .signedtype t s strict => .signedtype t s strict
  | .ascribed t => .ascribed (relocValType l t)

def relocCatch : Catch → Catch
  | .catch t lb => .catch (relocIdent l t) (relocIdent l lb)
  | .catchRef t lb => .catchRef (relocIdent l t) (relocIdent l lb)
  | .catchAll lb => .catchAll (relocIdent l lb)
  | .catchAllRef lb => .catchAllRef (relocIdent l lb)

def relocOnClause : OnClause → OnClause
  | .onLabel t lb => .onLabel (relocIdent l t) (relocIdent l lb)
  | .onSwitch t => .onSwitch (relocIdent l t)

def relocMatchPattern : MatchPattern → MatchPattern
  | .matchCast b t => .matchCast (b.map (relocIdent l)) (relocRefType l t)
  | .matchNull => .matchNull

/-- A located operator. -/
def relocLocated {α : Type} (x : Located α) : Located α := ⟨x.desc, l⟩

mutual

def relocInstr : Instr Loc → Instr Loc
  | .mk d _ h => .mk (relocDesc d) l (relocHints l h)

def relocDesc : InstrDesc Loc → InstrDesc Loc
  | .block lb t b => .block (lb.map (relocIdent l)) (relocFuncType l t) (relocBlock b)
  | .loop lb t b => .loop (lb.map (relocIdent l)) (relocFuncType l t) (relocBlock b)
  | .while_ lb c s b =>
    .while_ (lb.map (relocIdent l)) (relocInstr c) (relocOptInstr s) (relocBlock b)
  | .if_ lb t c a e =>
    .if_ (lb.map (relocIdent l)) (relocFuncType l t) (relocInstr c) (relocBlock a)
      (relocOptBlock e)
  | .tryTable lb t cs b =>
    .tryTable (lb.map (relocIdent l)) (relocFuncType l t) (cs.map (relocCatch l)) (relocBlock b)
  | .try_ lb t b cs ca =>
    .try_ (lb.map (relocIdent l)) (relocFuncType l t) (relocBlock b) (relocNamedBlocks cs)
      (relocOptBlock ca)
  | .tryCatch lb t b arms =>
    .tryCatch (lb.map (relocIdent l)) (relocFuncType l t) (relocBlock b) (relocArms arms)
  | .unreachable => .unreachable
  | .nop => .nop
  | .hole => .hole
  | .null => .null
  | .get x => .get (relocIdent l x)
  | .path ns x => .path (relocIdent l ns) (relocIdent l x)
  | .set x op v => .set (relocIdent l x) (op.map (relocLocated l)) (relocInstr v)
  | .tee x v => .tee (relocIdent l x) (relocInstr v)
  | .call f args => .call (relocInstr f) (relocInstrs args)
  | .tailCall f args => .tailCall (relocInstr f) (relocInstrs args)
  | .labelled x v => .labelled (relocIdent l x) (relocInstr v)
  | .char c => .char c
  | .string t b => .string (t.map (relocIdent l)) b
  | .int s => .int s
  | .float s => .float s
  | .cast v t => .cast (relocInstr v) (relocCastType l t)
  | .castDesc v n d => .castDesc (relocInstr v) n (relocInstr d)
  | .test v t => .test (relocInstr v) (relocRefType l t)
  | .nonNull v => .nonNull (relocInstr v)
  | .struct t fs => .struct (t.map (relocIdent l)) (relocInits fs)
  | .structDefault t => .structDefault (t.map (relocIdent l))
  | .structDesc d fs => .structDesc (relocInstr d) (relocInits fs)
  | .structDefaultDesc d => .structDefaultDesc (relocInstr d)
  | .structGet v f => .structGet (relocInstr v) (relocIdent l f)
  | .getDescriptor v => .getDescriptor (relocInstr v)
  | .structSet v f w => .structSet (relocInstr v) (relocIdent l f) (relocInstr w)
  | .array t i n => .array (t.map (relocIdent l)) (relocInstr i) (relocInstr n)
  | .arrayDefault t n => .arrayDefault (t.map (relocIdent l)) (relocInstr n)
  | .arrayFixed t es => .arrayFixed (t.map (relocIdent l)) (relocInstrs es)
  | .arraySegment t s o n =>
    .arraySegment (t.map (relocIdent l)) (relocIdent l s) (relocInstr o) (relocInstr n)
  | .arrayGet a i => .arrayGet (relocInstr a) (relocInstr i)
  | .arraySet a i v => .arraySet (relocInstr a) (relocInstr i) (relocInstr v)
  | .binOp o a b => .binOp (relocLocated l o) (relocInstr a) (relocInstr b)
  | .unOp o a => .unOp (relocLocated l o) (relocInstr a)
  | .let_ ps init =>
    .let_ (ps.map fun p => (p.1.map (relocIdent l), p.2.map (relocValType l)))
      (relocOptInstr init)
  | .br lb v => .br (relocIdent l lb) (relocOptInstr v)
  | .brIf lb c => .brIf (relocIdent l lb) (relocInstr c)
  | .brTable ls i => .brTable (ls.map (relocIdent l)) (relocInstr i)
  | .dispatch i cs d arms =>
    .dispatch (relocInstr i) (cs.map (relocIdent l)) (relocIdent l d) (relocNamedBlocks arms)
  | .match_ s arms d => .match_ (relocInstr s) (relocMatchArms arms) (relocBlock d)
  | .brOnNull lb v => .brOnNull (relocIdent l lb) (relocInstr v)
  | .brOnNonNull lb v => .brOnNonNull (relocIdent l lb) (relocInstr v)
  | .brOnCast lb t v => .brOnCast (relocIdent l lb) (relocRefType l t) (relocInstr v)
  | .brOnCastFail lb t v => .brOnCastFail (relocIdent l lb) (relocRefType l t) (relocInstr v)
  | .brOnCastDescEq lb n v d =>
    .brOnCastDescEq (relocIdent l lb) n (relocInstr v) (relocInstr d)
  | .brOnCastDescEqFail lb n v d =>
    .brOnCastDescEqFail (relocIdent l lb) n (relocInstr v) (relocInstr d)
  | .throw t args => .throw (relocIdent l t) (relocInstrs args)
  | .throwRef v => .throwRef (relocInstr v)
  | .contNew t v => .contNew (relocIdent l t) (relocInstr v)
  | .contBind a b args => .contBind (relocIdent l a) (relocIdent l b) (relocInstrs args)
  | .suspend t args => .suspend (relocIdent l t) (relocInstrs args)
  | .resume t hs args => .resume (relocIdent l t) (hs.map (relocOnClause l)) (relocInstrs args)
  | .resumeThrow t g hs args =>
    .resumeThrow (relocIdent l t) (relocIdent l g) (hs.map (relocOnClause l)) (relocInstrs args)
  | .resumeThrowRef t hs args =>
    .resumeThrowRef (relocIdent l t) (hs.map (relocOnClause l)) (relocInstrs args)
  | .switch t g args => .switch (relocIdent l t) (relocIdent l g) (relocInstrs args)
  | .on v hs => .on (relocInstr v) (hs.map (relocOnClause l))
  | .return_ v => .return_ (relocOptInstr v)
  | .sequence es => .sequence (relocInstrs es)
  | .select c a b => .select (relocInstr c) (relocInstr a) (relocInstr b)
  | .ifAnnotation c a e => .ifAnnotation (relocCond l c) (relocBlock a) (relocOptBlock e)

def relocArm : TryCatchArm Loc → TryCatchArm Loc
  | .mk t r ts b => .mk (t.map (relocIdent l)) r (ts.map (relocValType l)) (relocBlock b)

def relocBlock : Located (List (Instr Loc)) → Located (List (Instr Loc))
  | ⟨is, _⟩ => ⟨relocInstrs is, l⟩

def relocOptInstr : Option (Instr Loc) → Option (Instr Loc)
  | none => none
  | some i => some (relocInstr i)

def relocOptBlock : Option (Located (List (Instr Loc))) → Option (Located (List (Instr Loc)))
  | none => none
  | some b => some (relocBlock b)

def relocNamedBlocks :
    List (Ident × Located (List (Instr Loc))) → List (Ident × Located (List (Instr Loc)))
  | [] => []
  | (x, b) :: bs => (relocIdent l x, relocBlock b) :: relocNamedBlocks bs

def relocArms : List (TryCatchArm Loc) → List (TryCatchArm Loc)
  | [] => []
  | a :: as => relocArm a :: relocArms as

def relocInstrs : List (Instr Loc) → List (Instr Loc)
  | [] => []
  | i :: is => relocInstr i :: relocInstrs is

def relocInits : List (Ident × Option (Instr Loc)) → List (Ident × Option (Instr Loc))
  | [] => []
  | (x, v) :: fs => (relocIdent l x, relocOptInstr v) :: relocInits fs

def relocMatchArms :
    List (MatchPattern × Located (List (Instr Loc))) →
      List (MatchPattern × Located (List (Instr Loc)))
  | [] => []
  | (p, b) :: as => (relocMatchPattern l p, relocBlock b) :: relocMatchArms as

end

def relocAttribute (a : Attribute) : Attribute :=
  { name := a.name, value := relocOptInstr l a.value,
    guard := a.guard.map fun g => ⟨relocCond l g.desc, l⟩, span := l }

def relocImportKind : ImportKind → ImportKind
  | .func t s e => .func (t.map (relocIdent l)) (s.map (relocFuncType l)) e
  | .global m t => .global m (relocValType l t)
  | .tag t s => .tag (t.map (relocIdent l)) (s.map (relocFuncType l))
  | .memory a lim p sh => .memory a lim p sh
  | .table a r lim => .table a (relocRefType l r) lim

def relocImportDecl (d : Located ImportDecl) : Located ImportDecl :=
  ⟨{ id := relocIdent l d.desc.id, kind := relocImportKind l d.desc.kind,
     attributes := d.desc.attributes.map (relocAttribute l) }, l⟩

def relocDataElem : DataElem → DataElem
  | .string b => .string b
  | .run t vs => .run (relocStorageType l t) (vs.map (relocLocated l))
  | .v128 vs => .v128 (vs.map (relocLocated l))

def relocMemData (d : MemData Loc) : MemData Loc :=
  { name := d.name.map (relocIdent l), offset := relocInstr l d.offset,
    init := d.init.map (relocDataElem l) }

def relocDataMode : DataMode Loc → DataMode Loc
  | .passive => .passive
  | .active m o => .active (relocIdent l m) (relocInstr l o)

def relocElemMode : ElemMode Loc → ElemMode Loc
  | .passive => .passive
  | .active t o => .active (relocIdent l t) (relocInstr l o)

mutual

def relocField : ModuleField Loc → ModuleField Loc
  | .type_ r => .type_ (relocRecType l r)
  | .typeAlias x t => .typeAlias (relocIdent l x) (relocValType l t)
  | .func x t s (lb, body) as =>
    .func (relocIdent l x) (t.map (relocIdent l)) (s.map (relocFuncType l))
      (lb.map (relocIdent l), relocInstrs l body) (as.map (relocAttribute l))
  | .global x m t init as =>
    .global (relocIdent l x) m (t.map (relocValType l)) (relocInstr l init)
      (as.map (relocAttribute l))
  | .tag x t s as =>
    .tag (relocIdent l x) (t.map (relocIdent l)) (s.map (relocFuncType l))
      (as.map (relocAttribute l))
  | .memory x a lim p sh ds as =>
    .memory (relocIdent l x) a lim p sh (ds.map (relocMemData l)) (as.map (relocAttribute l))
  | .data x mode init as =>
    .data (x.map (relocIdent l)) (relocDataMode l mode) (init.map (relocDataElem l))
      (as.map (relocAttribute l))
  | .table x a r lim init as =>
    .table (relocIdent l x) a (relocRefType l r) lim (relocOptInstr l init)
      (as.map (relocAttribute l))
  | .elem x r mode init as =>
    .elem (relocIdent l x) (relocRefType l r) (relocElemMode l mode) (relocInstrs l init)
      (as.map (relocAttribute l))
  | .import_ m d => .import_ (relocLocated l m) (relocImportDecl l d)
  | .importGroup m ds => .importGroup (relocLocated l m) (ds.map (relocImportDecl l))
  | .moduleAnnotation as => .moduleAnnotation (as.map (relocAttribute l))
  | .conditional c a e => .conditional (relocCond l c) (relocFieldBlock a) (relocOptFieldBlock e)

def relocLocatedField : Located (ModuleField Loc) → Located (ModuleField Loc)
  | ⟨f, _⟩ => ⟨relocField f, l⟩

def relocLocatedFields : List (Located (ModuleField Loc)) → List (Located (ModuleField Loc))
  | [] => []
  | f :: fs => relocLocatedField f :: relocLocatedFields fs

def relocFieldBlock :
    Located (List (Located (ModuleField Loc))) → Located (List (Located (ModuleField Loc)))
  | ⟨fs, _⟩ => ⟨relocLocatedFields fs, l⟩

def relocOptFieldBlock :
    Option (Located (List (Located (ModuleField Loc)))) →
      Option (Located (List (Located (ModuleField Loc))))
  | none => none
  | some b => some (relocFieldBlock b)

end

/-- **Location erasure**: every location of the module becomes `l`. -/
def relocModule (m : Module Loc) : Module Loc := relocLocatedFields l m

end

end Silmaril.Wasm.Wax.Full
