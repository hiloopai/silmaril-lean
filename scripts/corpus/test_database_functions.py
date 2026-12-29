"""Paired symbol maps are shared; concrete statements belong to an artifact."""
import json
import unittest

from database import paired_rows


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
