# Framed SQLite records

[Record format §2.1](https://www.sqlite.org/fileformat.html#record_format)
describes the header-size varint, serial types and bodies. The payload length
on the [B-tree cell](https://www.sqlite.org/fileformat.html#b_tree_pages)
frames the record. A spilled payload needs its overflow bytes before parsing.

* `Record.Parsed` is an unchecked collection of views. `Parsed.WellFormed`
  binds it to the persistent reader. `parse?_admission` characterizes the
  permitted tags and exact width. `parse?_layout` gives each body offset.
* `deparse_of_parse` recovers the visible bytes even when the source aliases
  part of a larger file. `parsePrefix?_iff` also recovers the same view
  objects in the reverse direction for standalone frames. Repacking a subview
  can change its backing and offsets.
* `RawValue` preserves TEXT bytes and REAL bits. It forgets integer widths
  and header spelling. `decodeRaw?_projection` accounts for strict text
  decoding in the file encoding. A list of storage values still needs schema
  interpretation for aliases, absent trailing columns and defaults.
* `Write.localWithLimit?_isSome` describes the size guards of the existing
  UTF-8 format-4 writer. It does not establish a general writer round trip,
  free space on a particular page, schema-format admission or I/O guarantees.

Run `lake build --wfail +Silmaril.Formats.Sqlite.Record.Stream.Checks`.
