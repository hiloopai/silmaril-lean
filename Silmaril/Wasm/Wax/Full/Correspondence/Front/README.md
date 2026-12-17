# WAX front-end correctness

[Front](../Interfaces/Defs.lean) relates independent source judgments to the
full WAX front end. [`front_iff_stages`](Thms.lean) proves that three local
equivalences are necessary and sufficient.

1. String lexing agrees with the token relation.
2. Parsing agrees with the located field relation on lexical images.
3. Specialization agrees with the selection relation on raw grammar images.

[`Parse.Fields.decode_iff` and `lex_iff`](../../Parse/Fields/Thms.lean)
account for all byte inputs. Successful decoding gives exactly the UTF-8
encoding and scalar byte offsets of a string. The converse uses the
existing encoding theorem. The proof decreases the remaining byte count.
The factorization preserves the located AST and the existing order of
parsing, `-D` specialization and downstream feature and typing checks.
It characterizes success, without changing precedence or error reporting.

## Partial lexer and parser

[`partialFieldGrammar`](Defs.lean) uses local longest-match obligations and
the existing [field productions](../../Parse/Fields/Defs.lean) for aliases,
inner annotations and nested variable guards. It takes a selection relation
as a parameter. Its raw derivations imply successful parsing with an
explicit final EOF. Absence of a derivation does not imply rejection.

[`partialFieldGrammar.blockCommentGap`](Tests.lean) proves that production
parses `/**/` as an empty module, yet this partial relation cannot satisfy
`Front` for any choice of selection. Its lexer omits block comments.
The [production scanner and its specification](../../Parse/BlockComment/Thms.lean)
already handle nesting. The partial parser also omits most field and
expression forms. No full grammar instance or specialization law is supplied.

Reference rules are in the WAX 0.3.0
[lexer](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/lexer.ml#L66-L89)
and [parser](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/parser.mly#L1563-L1586).

```sh
lake build --wfail +Silmaril.Wasm.Wax.Full.Correspondence.Front.Tests
```
