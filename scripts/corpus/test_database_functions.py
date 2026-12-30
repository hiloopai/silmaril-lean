"""Canonical rows stream once; paired maps can share unannotated rows."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from database import canonical_rows, function_rows, paired_rows


class CanonicalRows(unittest.TestCase):
    def test_header_precedes_rows_and_concrete_evidence_overrides_context(self):
        artifact = {'project': 'example', 'build': {'target': 'x86_64-linux-gnu'},
                    'path': 'corpus/elf/example/x86_64/lib.so'}
        statement = {'kind': 'contextual_c_to_elf', 'function_symbol': 'clone',
                     'function_address': 20, 'declaration': 'Example.clone'}
        with tempfile.TemporaryDirectory() as tmp, patch('database.ROOT', Path(tmp)):
            project = Path(tmp) / 'corpus/example'
            symbols = project / 'funcmap/x86_64/lib.so.json'
            symbols.parent.mkdir(parents=True)
            symbols.write_text(json.dumps({'functions': [
                {'symbol': 'clone', 'value': 10, 'size': 4},
                {'symbol': 'clone', 'value': 20, 'size': 8},
                {'symbol': 'other', 'value': 30, 'size': 4}]}))
            contexts = project / 'tv/x86_64/lib.so.tsv'
            contexts.parent.mkdir(parents=True)
            contexts.write_text('# {"arch":"x86_64"}\n# columns\n\nclone\t10\t4\tpiece\ta,b\n')
            rows = canonical_rows(artifact, [statement])
            self.assertEqual(artifact['source_mapping_evidence'], {'arch': 'x86_64'})
            first, second, third = rows
        self.assertEqual([row[:4] for row in (first, second, third)],
                         [(0, 'clone', 10, 4), (1, 'clone', 20, 8), (2, 'other', 30, 4)])
        context = json.loads(first[-1])['tv_context']
        self.assertEqual((context['decomposition'], context['blockers']), ('piece', ['a', 'b']))
        self.assertEqual(json.loads(second[-1])['tv_context']['statements'],
                         [{'kind': 'contextual_c_to_elf', 'declaration': 'Example.clone'}])
        self.assertEqual(json.loads(third[-1])['tv_context'], {'status': 'no context row found'})

    def test_stream_does_not_retain_annotations_or_hide_invalid_tail(self):
        first = {'symbol': 'good', 'value': 10, 'size': 4}
        rows = function_rows([first, {'symbol': 'bad'}], [], 'example', contexts={})
        self.assertEqual(next(rows)[:4], (0, 'good', 10, 4))
        self.assertNotIn('tv_context', first)
        with self.assertRaises(KeyError):
            next(rows)


class PairedRows(unittest.TestCase):
    def setUp(self):
        self.functions = [{'name': 'clone', 'value': 10, 'size': 4},
                          {'symbol': 'clone', 'value': 20, 'size': 4},
                          {'symbol': 'clone', 'value': 20, 'size': 8}]
        self.pair = json.dumps({'unstripped_function_symbols': self.functions})

    def test_scoped_evidence_neither_reads_nor_populates_plain_cache(self):
        statement = {'kind': 'contextual_c_to_elf', 'declaration': 'Example.clone',
                     'status': 'stated-unproved', 'function_symbol': 'clone',
                     'function_addresses': {'a': 10, 'b': 20}, 'function_size': 4}
        plain = [(i, 'clone', f['value'], f['size'], json.dumps(f))
                 for i, f in enumerate(self.functions)]
        cache = {}
        for path, match in [('a', 0), ('b', 1)]:
            rows = paired_rows(self.pair, [statement], path, cache)
            self.assertEqual(len(rows), len(plain))
            for i, row in enumerate(rows):
                if i != match:
                    self.assertEqual(row, plain[i])
                    continue
                mapping = json.loads(row[-1])
                self.assertEqual(mapping['formal_statements'], [
                    {'kind': 'contextual_c_to_elf', 'declaration': 'Example.clone',
                     'status': 'stated-unproved'}])
                self.assertEqual(mapping['tv_context']['statements'], mapping['formal_statements'])
            self.assertEqual(paired_rows(self.pair, [], 'plain', cache), plain)

    def test_reuse_requires_identical_input(self):
        cache = {}
        rows = paired_rows(self.pair, [], 'a', cache)
        self.assertIs(paired_rows(self.pair, [], 'b', cache), rows)
        with self.assertRaises(json.JSONDecodeError):
            paired_rows(self.pair[:-1], [], 'a', cache)
        with self.assertRaises(KeyError):
            paired_rows('{"unstripped_function_symbols": [{"name": "bad"}]}', [], 'b', cache)
