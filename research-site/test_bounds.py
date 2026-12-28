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

    def algebraic_case(self):
        item=self.events[-1]
        item['url']=item['url'].replace('/example/paper.pdf','/example/v2/paper.pdf')
        self.row['source_subdir']='v2'
        self.events[0]['bound']['value']='1/20'
        item['bound'].update(value='c*',proof='v2/proof.lean',checks='v2/checks.txt',
            algebraic=dict(lower='0.05173011231861822684',upper='0.05173011231861822685',
                           formula='v2/formula.lean',enclosure='v2/enclosure.lean',digits=15))
        return item['bound']

    def test_algebraic_edition(self):
        self.algebraic_case()
        bounds.prepare(self.row,self.events)
        old,new=self.row['bound_versions']
        self.assertEqual('Improved bound',new['change'])
        self.assertEqual('Example coefficient c = 1/20',bounds.label(self.row,old))
        self.assertEqual('Example coefficient c* ≈ 0.051730112318618…',bounds.label(self.row,new))
        url=self.events[-1]['url'].rsplit('/',1)[0]
        self.assertEqual(url+'/formula.lean',new['links']['Exact formula'])
        self.assertEqual(url+'/enclosure.lean',new['links']['Enclosure proof'])
        self.assertIn('0.05173011231861822684',bounds.keywords(self.row))
        self.assertIn('0.05173011231861822685',bounds.keywords(self.row))
        self.assertIn('previously 1/20',bounds.update(self.row,self.events[-1])[1])
        with patch.dict(publication.HISTORY,example=self.events):
            doc=html.fragment_fromstring(publication.history(self.row),create_parent='div')
            self.assertIn('c* ≈ 0.051730112318618…',doc.text_content())
            self.assertIn('c*',publication.edition_citation(self.row,new))

    def test_compare_without_rounding(self):
        item=self.algebraic_case()
        # These values have indistinguishable binary64 approximations.
        self.assertEqual(1,bounds.compare(item,dict(value='0.05173011231861822684')))
        self.assertEqual(-1,bounds.compare(item,dict(value='0.05173011231861822685')))
        with self.assertRaises(ValueError):
            bounds.compare(item,dict(value='0.051730112318618226845'))
        other=deepcopy(item)
        other['algebraic']['lower']='0.05173011231861822685'
        other['algebraic']['upper']='0.05173011231861822686'
        self.assertEqual(bounds.decimal_prefix(item),bounds.decimal_prefix(other))
        self.assertEqual(-1,bounds.compare(item,other))
        self.row['tracked_bound']['direction']='upper'
        with self.assertRaises(ValueError):
            bounds.prepare(self.row,self.events)
        self.events[0]['bound']['value']='0.06'
        bounds.prepare(self.row,self.events)
        self.assertEqual('Improved bound',self.row['bound_versions'][-1]['change'])

    def test_algebraic_headline_and_archive(self):
        bound=self.algebraic_case()
        bound['algebraic'].update(label='Sharp stability coefficient',statement='1.1')
        self.row['tracked_bound'].update(formula=r'\nu(T)\ge 2\sqrt{3}-\sqrt{6}+c_*(1-\ell/d)',
                                         explanation='A certified coefficient.')
        self.row['edition_files']={'v1':[dict(label='Earlier source',file='supplement.pdf')]}
        bounds.prepare(self.row,self.events)
        old,new=self.row['bound_versions']
        panel=html.fragment_fromstring(bounds.overview(self.row))
        self.assertIn('Sharp stability coefficient c* ≈ 0.051730112318618…',panel.text_content())
        self.assertIn('Example coefficient c = 1/20',bounds.label(self.row,old))
        self.assertEqual(panel.xpath('.//a[text()="Theorem 1.1"]/@href'),['read/index.html#statement-1-1'])
        for key in ['Exact formula','Enclosure proof']:
            self.assertIn(new['links'][key],panel.xpath('.//a/@href'))
        self.assertEqual(panel.xpath('.//nav//strong/text()'),['c* ≈ 0.051730112318618…','1/20'])
        historical=bounds.revision(self.row,self.events[0])[1]
        self.assertIn('/blob/'+'a'*40+'/example/supplement.pdf',historical)
        self.assertNotIn('supplement.pdf',bounds.revision(self.row,self.events[-1])[1])

    def test_reject_bad_intervals(self):
        item=self.algebraic_case()
        for bad in (dict(lower=0.05),dict(lower='0.08'),dict(upper='0.055'),
                    dict(formula='old.lean'),dict(enclosure='v2/../old.lean'),
                    dict(digits=21),dict(digits=0),dict(formula='')):
            events=deepcopy(self.events)
            events[-1]['bound']['algebraic'].update(bad)
            with self.assertRaises(ValueError):
                bounds.prepare(self.row,events)
        item['value']='0.05173'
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
