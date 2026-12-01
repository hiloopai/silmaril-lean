# RFC 2047 encoded-words in message and MIME part headers

Import `Silmaril.Formats.Email.Mime.EncodedWord`. The public relation
`Decodes site wire value` connects a complete wire spelling (`List UInt8`) to
its charset label as written, decoded octets and interpreted text. The
`receive_decodes` theorem embeds every successful receiver result into this
grammar. Use `receive_comp` with an `EncRel Value α` for an outer application.
[Definitions](Defs.lean) · [Theorems](Thms.lean)

## Contract with the IMF grammar

Parse the field name, body structure, comments, quoted-pairs and words before
decoding. Retain source spans and folding bytes. Supply each whole candidate
with a `Site` that identifies its context and the actual boundary on each side.
The MIME entity layer consumes unfolded field values. Keep the original spans
alongside those values for this interface. Recognition works with or without
a MIME-Version header. [MIME entity headers](../Entity/Headers.lean) · [RFC 2047 §§5–6](https://www.rfc-editor.org/rfc/rfc2047#section-5)

| IMF production at the source span | Input to this module |
| --- | --- |
| Eligible unstructured text (e.g. Subject, Comments, a user-defined field, or a MIME part field defined as `*text`) | Supply a whole run from field edge or linear whitespace to field edge or linear whitespace. Parentheses are ordinary text here. |
| A whole word of a phrase (e.g. display name) | The sender requires linear whitespace next to words, text and specials. For receipt, `phraseToken` marks an independently established IMF token boundary, as specified by §6.1(2). |
| A ctext position in a structured comment | `commentSyntax` marks a structural boundary such as the opening or closing delimiter. Adjacent ctext and encoded-words require linear whitespace. |
| Addr-spec, quoted-string, Received, Content-Type or Content-Disposition parameter, other structured positions | Supply the corresponding forbidden context. Field-wide exclusions take precedence over a local comment or phrase. |
| A proposed cut inside an uninterrupted atom or text run | `joined` prevents recognition. |

Call `receive site wire` on the original candidate. It accepts §2 envelopes
up to **75 ASCII octets** including both markers, the labels and all separators.
Both labels must be nonempty tokens. Unrecognized sites and nonmatching
envelopes yield `ordinary`. A recognized envelope can separately report broken
B/Q contents, an unsupported encoding, an unsupported charset with exact decoded
octets, or invalid characters in a supported charset. Each result is local to
one token. [Wire syntax](Syntax.lean) · [Checked examples](Examples.lean)

B decodes a single standard padded base64 stream. All symbols participate.
Bad padding, nonzero unused bits and foreign symbols fail in this profile.
Q accepts literal bytes allowed by the site, `_` for byte 0x20 and complete
`=HH` escapes (either hex case on receipt). Phrase literals are ASCII letters,
digits and `!*+-/`. Comment literals exclude parentheses and backslash.
An escaped version of a prohibited literal can still carry that octet. The
body-transfer library supplies unwrapped base64 digits and individual hex
operations. Body filtering, transport padding, soft breaks and hard breaks have
no production inside a word. [B/Q grammar](Content.lean) · [MIME body transfer](../Transfer.lean)

Interpretation starts afresh for every word. The profile implements US-ASCII
(octets below 128), ISO-8859-1 (one scalar per octet) and UTF-8 (well-formed,
complete scalar sequences). Latin-1 also accepts its registered token aliases.
Label matching is ASCII case-insensitive. Unknown labels retain their spelling
and payload. Stateful encodings would additionally require a charset-specific
check that each word starts and finishes in ASCII mode. RFC 2231 language suffix
interpretation and charset registry lookup are outside this profile. [RFC 2047 §§3–5](https://www.rfc-editor.org/rfc/rfc2047#section-3)

## Display and generation

For a run in one context, call `displayRun ctx left right first rest` with the
exterior edges, first token and successive pairs of exact gap and token octets.
The function derives interior edges from the gaps. For example, a folded gap
between B-encoded `☃` and Q-encoded `_Andr=E9` disappears, while the encoded
leading space survives. A gap adjoining ordinary text remains in source form.
For independently parsed spans use `Result.display` and `displayGap` with the
complete intervening gap. The receiver uses the §2 recognition result for
whitespace elision. For the other registered ISO-8859 charsets it displays each
ASCII octet directly and uses U+FFFD for each unmapped high octet. Other failures
display the source. The caller unfolds retained whitespace and renders text
appropriately for the output device. A decoded comma, angle bracket or
control character is display data.
The finite name table uses the RFC 2047 token aliases in IANA MIBenum 4–13,
81–82, 84–85, 109–112 and 2259. Registry CSV SHA-256
`1de1a2784005b4a44707191422aa2a9903b5953bb20814a17bbe4f3d58f83fa8`.
[IANA character sets](https://www.iana.org/assignments/character-sets/character-sets-1.csv) · [RFC 2047 §§7–8](https://www.rfc-editor.org/rfc/rfc2047#section-7) · [Display witnesses](Examples.lean) · [RFC 2047 §§6.2–6.3](https://www.rfc-editor.org/rfc/rfc2047#section-6.2)

`generate? site charset method payload` checks sender placement, complete
characters, a nonempty encoded-text and the whole-word bound. This sender
writes unwrapped B or uppercase Q escapes for every octet. For a longer value
the composer splits at character boundaries and separates words with linear
whitespace. It applies `fitsWordField` to the entire folded field containing
encoded-words. The 76-column limit includes the field name, colon and
continuation whitespace and excludes each CRLF. The IMF layer validates the
line syntax. `reservedLiteral` identifies §7 lookalikes that a composer must
emit as valid encoded-words in the applicable productions. The composer also
chooses text suitable for display under the §5 printable/whitespace
recommendation. [Sender rules](Syntax.lean) · [Sender round trip](Thms.lean)

RFC 6532 direct UTF-8 belongs to the internationalized IMF grammar. Its
generation policy discourages encoded-words. An existing encoded-word may
still be recognized at an eligible site. An agent converting one to direct
UTF-8 must verify the resulting field syntax before emitting it. This module
returns display values and leaves wire rewriting to that agent. [RFC 6532 §§3.2, 3.6](https://www.rfc-editor.org/rfc/rfc6532#section-3.6)

## Verification

Run from the root with the pinned `lean-toolchain`.

```sh
lake build --wfail +Silmaril.Formats.Email.Mime.EncodedWord +Silmaril.Formats.Email.Mime.EncodedWord.Audits
make check CHECK_TARGETS='+Silmaril.Formats.Email.Mime.EncodedWord +Silmaril.Formats.Email.Mime.EncodedWord.Audits'
```

The audit imports the proofs and examples and checks transitive axioms. The
round trips cover the two content encoders and every successfully generated
word in the three implemented charsets. Recognition assumes the supplied IMF
context. The theorems cover individual words and composition with another
relation. [Audit](Audits.lean) · [Proofs](../../../../Proofs/Formats/Email/Mime/EncodedWord/Basic.lean)

## Sources

- K. Moore, RFC 2047 (1996), §§2–8. RFC Editor text SHA-256 `f3b1356151ae24d616076880115c5ac0c313a88bcbe76d32d0cacf4b5f24f01d`. The verified corrections restore the backslash in the token and comment rules. The phrase Q whitelist applies to encoded-text, as discussed in held EID 5469. [RFC text](https://www.rfc-editor.org/rfc/rfc2047.txt) · [EID 504](https://www.rfc-editor.org/errata/eid504) · [EID 506](https://www.rfc-editor.org/errata/eid506) · [EID 5469](https://www.rfc-editor.org/errata/eid5469)
- A. Yang, S. Steele and N. Freed, RFC 6532 (2012), §§3.2 and 3.6. RFC Editor text SHA-256 `154317842bdd99e2030117a808d2d74039932d1c1c3d4b014cc865069066c6cb`. [RFC text](https://www.rfc-editor.org/rfc/rfc6532.txt)
