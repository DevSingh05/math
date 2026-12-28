"""Exercise revision handling in memory, without modifying the public records."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from lxml import html
import bounds
import publication


class EditionTest(unittest.TestCase):
    def setUp(self):
        self.row = dict(slug='example', source_commit='b'*40, links=[], pdf=True, local_pdf='paper.pdf',
                        tracked_bound=dict(label='Example coefficient', symbol='c', direction='lower'))
        self.events = [dict(date=day, kind='paper', detail='Example for testing.',
                            url='https://github.com/DevSingh05/math/blob/'+sha+'/example/paper.pdf',
                            bound=dict(value=fraction, proof='proof.lean', title='Example', edition=label))
                       for day,sha,fraction,label in [('2026-12-28','a'*40,'1/7','v1'),
                                                      ('2027-01-05','b'*40,'1/6','v2')]]

    def test_versions(self):
        with patch.dict(publication.HISTORY, example=self.events):
            first = dict(self.row,source_commit='a'*40)
            bounds.prepare(first,self.events[:1])
            original = publication.edition_citation(first,first['bound_versions'][0])
            bounds.prepare(self.row,self.events)
            old,current = self.row['bound_versions']
            self.assertEqual(original,publication.edition_citation(self.row,old))
            self.assertEqual('Improved bound',current['change'])
            self.assertEqual('1/7',current['previous'])
            self.assertIn('1/7',bounds.keywords(self.row))
            self.assertIn('1/6',bounds.keywords(self.row))
            page = html.fragment_fromstring(publication.history(self.row),create_parent='div')
            self.assertEqual(page.xpath('//li/@id'),['rev-'+k*12 for k in 'ba'])
            for v in [old,current]:
                li=page.get_element_by_id('rev-'+v['pin'][:12])
                self.assertIn(v['pin'],li.xpath('.//a[text()="Lean proof"]/@href')[0])
            dates,meta,bib = publication.citation(self.row,'https://example.org/','Example')
            self.assertIn('2026/12/28',meta)
            self.assertIn('2027-01-05',dates)
            self.assertIn('b'*40,bib)
            self.assertNotIn('a'*40,bib)
            anchor, detail = bounds.update(self.row,self.events[-1])
            self.assertEqual(anchor,'rev-'+'b'*12)
            for f in ['1/6','1/7']:self.assertIn(f,detail)

    def test_comparisons(self):
        for direction,value,change in [('upper','1/8','Improved bound'),
                                       ('lower','2/14','Bound unchanged')]:
            self.row['tracked_bound']['direction']=direction
            self.events[1]['bound']['value']=value
            bounds.prepare(self.row,self.events)
            self.assertEqual(self.row['bound_versions'][-1]['change'],change)

    def test_regression_needs_correction(self):
        self.events[1]['bound']['value']='1/8'
        with self.assertRaises(ValueError):bounds.prepare(self.row,self.events)
        self.events[1]['bound']['correction']=True
        bounds.prepare(self.row,self.events)
        self.assertEqual(self.row['bound_versions'][-1]['change'],'Correction')

    def test_invalid_or_missing_source(self):
        for change in [{'proof':'../other.lean'}, {'edition':'v1'}, {'hexagon':'unversioned'}]:
            events=deepcopy(self.events)
            events[-1]['bound'].update(change)
            with self.assertRaises(ValueError):bounds.prepare(self.row,events)
        with self.assertRaises(ValueError):bounds.prepare(self.row,self.events[::-1])
        with self.assertRaises(ValueError):bounds.prepare(dict(self.row,source_commit='a'*40),self.events)
        with self.assertRaises(ValueError):bounds.prepare(self.row,self.events+[dict(date='2027-01-06',kind='paper')])

    def test_nested_edition(self):
        self.events[-1]['url'] = self.events[-1]['url'].replace('/example/paper.pdf','/example/v2/paper.pdf')
        self.row['source_subdir'] = 'v2'
        with self.assertRaises(ValueError):
            bounds.prepare(self.row,self.events)
        item = self.events[-1]['bound']
        item['proof'] = 'v2/Lean/Lower.lean'
        item['checks'] = 'v2/Lean/Verification.txt'
        bounds.prepare(self.row,self.events)
        current = self.row['bound_versions'][-1]
        self.assertTrue(current['links']['Lean proof'].endswith('/example/v2/Lean/Lower.lean'))
        self.assertTrue(current['links']['Verification'].endswith('/example/v2/Lean/Verification.txt'))
        with self.assertRaises(ValueError):
            bounds.prepare(dict(self.row,source_subdir='v1'),self.events)
        item['checks'] = 'Lean/Verification.txt'
        with self.assertRaises(ValueError):
            bounds.prepare(self.row,self.events)

    def test_site_update_does_not_change_mathematics(self):
        note=dict(kind='catalogue',date='2027-02-15',detail='Link maintenance.',
                  url='https://github.com/DevSingh05/math/commit/'+'c'*40)
        events = self.events + [note]
        with patch.dict(publication.HISTORY,example=events):
            bounds.prepare(self.row,events)
            self.assertEqual(len(self.row['bound_versions']),2)
            self.assertEqual(publication.snapshots('example'),self.events)


if __name__=='__main__':
    unittest.main()
