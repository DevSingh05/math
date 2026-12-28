"""Exercise note-specific history with synthetic records in memory."""
from copy import deepcopy
from fractions import Fraction
from unittest.mock import patch
import unittest
from lxml import html
import bounds
import publication
import editorial

class NoteHistory(unittest.TestCase):
    def setUp(self):
        self.r=dict(slug='example',source_commit='b'*40,source_subdir='v2',links=[], pdf=False,
                    tracked_bound=dict(format='note',symbol='c',label='Uniform excess',direction='lower',
                                       formula=r'c=10^{-5000}',explanation='Sample only.'))
        self.events=[]
        for i,a in enumerate(('a','b'),1):
            version='v'+str(i)
            bound=dict(value='1e-5000',summary='Summary.pdf',proof=version+'/Lean/Result.lean',
                       checks=version+'/Verification.txt',title='Example',edition=version)
            if i==1:bound.update(value='> 0',positive_only=True)
            self.events.append(dict(date='2026-12-28',kind='source',detail='Test fixture',bound=bound,
                url='https://github.com/DevSingh05/math/blob/'+a*40+'/example/'+version+'/README.md'))

    def test_exact_history(self):
        with patch.dict(publication.HISTORY, example=self.events):
            bounds.prepare(self.r,self.events)
            first,last=self.r['bound_versions']
            self.assertEqual(last['change'],'First explicit bound')
            self.assertEqual(bounds.interval(last)[0],Fraction(1,10**5000))
            self.assertIn('c > 0',bounds.keywords(self.r))
            self.assertIn('c = 1e-5000',bounds.keywords(self.r))
            self.assertIn('1e-5000',bounds.update(self.r,self.events[1])[1])
            self.assertIn('positive, unspecified',bounds.update(self.r,self.events[1])[1])
            self.assertEqual(bounds.compare(last,dict(value='1e-5001')),1)
            self.assertEqual(bounds.compare(last,dict(value='1e-4999')),-1)
            html1=html.fragment_fromstring(bounds.overview(self.r),create_parent='div')
            self.assertTrue(html1.xpath('.//msup'))
            self.assertIn('5000',html1.text_content())
            self.assertIn('v1',html1.text_content())
            self.assertIn('v2',html1.text_content())
            for v in (first,last):
                body=publication.edition_citation(self.r,v)
                self.assertIn(v['source'],body)
                self.assertIn(v['pdf'],body)
                self.assertIn('Research note',body)
                self.assertIn(v['value'],body)
                self.assertIn(v['pin'],body)

    def test_note_index_and_archive(self):
        self.r.update(number=99,title='Example',short_title='Example',extent='Sample',teaser='Sample',
                      source_html='Example',summary_html='Sample',evidence=['test'],result='partial',
                      scope='partial',topic='Geometry',subjects=['Geometry'],method='written',
                      lean='none',has_note=True,credit='',supplements=0,origin='Paper',
                      edition_files={'v1':[{'file':'First.zip','label':'Proof bundle (ZIP)'}],
                                     'v2':[{'file':'Proof.zip','label':'Proof bundle (ZIP)'}]})
        with patch.dict(publication.HISTORY,example=self.events):
            bounds.prepare(self.r,self.events)
            first,last=self.r['bound_versions']
            card=html.fragment_fromstring(editorial.listing(self.r))
            page=html.fragment_fromstring(publication.history(self.r),create_parent='div')
            self.assertEqual('0',card.get('data-pdf'))
            self.assertIn('1e-5000',card.text_content())
            for v in [first,last]:
                self.assertIn(v['value'],card.get('data-key'))
                self.assertIn(v['edition'],card.get('data-key'))
                node=page.get_element_by_id('rev-'+v['pin'][:12])
                self.assertIn(v['source'],node.xpath('.//a/@href'))
                self.assertIn(v['value'],node.text_content())
                self.assertTrue(any(href.endswith('.zip') for href in node.xpath('.//a/@href')))
                self.assertIn('editions/'+v['pin'][:12]+'.bib',node.xpath('.//a/@href'))
            self.assertEqual(len(page.xpath('.//li')),2)
            self.assertIn('First explicit bound',page.text_content())

    def test_reject_regression(self):
        for i,changes in [(0,{'value':'0'}),(0,{'positive_only':False}),(1,{'value':'0'}),
            (1,{'value':'-1e-5000'}),(1,{'summary':'../bad.pdf'}),(1,{'proof':'v1/old.lean'}),
            (1,{'positive_only':True,'value':'> 0'}),(1,{'edition':'v3'})]:
            history=deepcopy(self.events)
            history[i]['bound'].update(changes)
            with self.assertRaises(ValueError):bounds.prepare(self.r,history)

    def test_no_fictitious_zero(self):
        with self.assertRaises(ValueError):
            bounds.interval(self.events[0]['bound'])

if __name__=='__main__':unittest.main()
