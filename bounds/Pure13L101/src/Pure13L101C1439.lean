import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40252 : Forces 13 101 9 [1,5,0,0,4,0,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step144691 : Forces 13 101 11 [1,5,8,0,4,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144692 : Forces 13 101 11 [1,5,8,10,4,0,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step144693 : Forces 13 101 11 [1,5,8,0,4,10,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step223126 : Forces 13 101 12 [1,5,8,0,4,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223127 : Forces 13 101 12 [1,5,8,11,4,0,10,0,3,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316626 : Forces 13 101 13 [1,5,8,0,4,11,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316627 : Forces 13 101 13 [1,5,8,12,4,11,10,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step316628 : Forces 13 101 13 [1,5,8,0,4,11,10,12,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316629 : Forces 13 101 13 [1,5,8,0,4,11,10,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step223128 : Forces 13 101 12 [1,5,8,0,4,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316628⟩, True.intro⟩, step316629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223129 : Forces 13 101 12 [1,5,8,0,4,0,10,11,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223130 : Forces 13 101 12 [1,5,8,0,4,0,10,0,3,11,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144694 : Forces 13 101 11 [1,5,8,0,4,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223127⟩, True.intro⟩, step223128⟩, True.intro⟩, step223129⟩, True.intro⟩, step223130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144695 : Forces 13 101 11 [1,5,8,0,4,0,0,10,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144696 : Forces 13 101 11 [1,5,8,0,4,0,0,0,3,10,7,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83712 : Forces 13 101 10 [1,5,8,0,4,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144692⟩, True.intro⟩, step144693⟩, step144694⟩, step144695⟩, True.intro⟩, step144696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40253 : Forces 13 101 9 [1,5,8,0,4,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83712
  decide +kernel

theorem step144697 : Forces 13 101 11 [1,5,0,8,4,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step144698 : Forces 13 101 11 [1,5,10,8,4,0,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step223131 : Forces 13 101 12 [1,5,0,8,4,10,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223132 : Forces 13 101 12 [1,5,11,8,4,10,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386157 : Forces 13 101 14 [1,5,0,8,4,10,11,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386158 : Forces 13 101 14 [1,5,13,8,4,10,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step386159 : Forces 13 101 14 [1,5,0,8,4,10,11,13,3,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step386160 : Forces 13 101 14 [1,5,0,8,4,10,11,0,3,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step316630 : Forces 13 101 13 [1,5,0,8,4,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386159⟩, True.intro⟩, step386160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223133 : Forces 13 101 12 [1,5,0,8,4,10,11,0,3,0,7,2] [] Required := by
  refine advance 3 5 ?_ step316630
  decide +kernel

theorem step223134 : Forces 13 101 12 [1,5,0,8,4,10,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223135 : Forces 13 101 12 [1,5,0,8,4,10,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144699 : Forces 13 101 11 [1,5,0,8,4,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223133⟩, step223134⟩, True.intro⟩, step223135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223136 : Forces 13 101 12 [1,5,0,8,4,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223137 : Forces 13 101 12 [1,5,11,8,4,0,10,0,3,0,7,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step386161 : Forces 13 101 14 [1,5,0,8,4,11,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386162 : Forces 13 101 14 [1,5,13,8,4,11,10,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step386163 : Forces 13 101 14 [1,5,0,8,4,11,10,13,3,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step386164 : Forces 13 101 14 [1,5,0,8,4,11,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step316631 : Forces 13 101 13 [1,5,0,8,4,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386163⟩, True.intro⟩, step386164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223138 : Forces 13 101 12 [1,5,0,8,4,11,10,0,3,0,7,2] [] Required := by
  refine advance 3 5 ?_ step316631
  decide +kernel

theorem step223139 : Forces 13 101 12 [1,5,0,8,4,0,10,11,3,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step386165 : Forces 13 101 14 [1,5,0,8,4,0,10,0,3,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step386166 : Forces 13 101 14 [1,5,13,8,4,0,10,0,3,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step386167 : Forces 13 101 14 [1,5,0,8,4,13,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step386168 : Forces 13 101 14 [1,5,0,8,4,0,10,13,3,11,7,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step316632 : Forces 13 101 13 [1,5,0,8,4,0,10,0,3,11,7,2] [] Required := by
  refine splitGap ?_ step386165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386166⟩, True.intro⟩, True.intro⟩, step386167⟩, True.intro⟩, step386168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223140 : Forces 13 101 12 [1,5,0,8,4,0,10,0,3,11,7,2] [] Required := by
  refine advance 3 5 ?_ step316632
  decide +kernel

theorem step144700 : Forces 13 101 11 [1,5,0,8,4,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223137⟩, True.intro⟩, True.intro⟩, step223138⟩, True.intro⟩, step223139⟩, True.intro⟩, step223140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144701 : Forces 13 101 11 [1,5,0,8,4,0,0,10,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step144702 : Forces 13 101 11 [1,5,0,8,4,0,0,0,3,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step83713 : Forces 13 101 10 [1,5,0,8,4,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144698⟩, True.intro⟩, True.intro⟩, step144699⟩, step144700⟩, step144701⟩, True.intro⟩, step144702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40254 : Forces 13 101 9 [1,5,0,8,4,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83713
  decide +kernel

theorem step144703 : Forces 13 101 11 [1,5,0,0,4,8,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step223141 : Forces 13 101 12 [1,5,10,0,4,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223142 : Forces 13 101 12 [1,5,10,11,4,8,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step386169 : Forces 13 101 14 [1,5,10,0,4,8,11,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386170 : Forces 13 101 14 [1,5,10,13,4,8,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386171 : Forces 13 101 14 [1,5,10,0,4,8,11,13,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386172 : Forces 13 101 14 [1,5,10,0,4,8,11,0,3,13,7,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step316633 : Forces 13 101 13 [1,5,10,0,4,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386171⟩, True.intro⟩, step386172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223143 : Forces 13 101 12 [1,5,10,0,4,8,11,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316633
  decide +kernel

theorem step386173 : Forces 13 101 14 [1,5,10,0,4,8,0,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386174 : Forces 13 101 14 [1,5,10,13,4,8,0,11,3,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904c739839ca),(2857,p 0x39ce)] ?_
  decide +kernel

theorem step450161 : Forces 13 101 18 [1,5,10,0,4,8,13,11,3,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450162 : Forces 13 101 18 [1,5,10,17,4,8,13,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step450163 : Forces 13 101 18 [1,5,10,0,4,8,13,11,3,17,7,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step447967 : Forces 13 101 17 [1,5,10,0,4,8,13,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step450161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440700 : Forces 13 101 16 [1,5,10,0,4,8,13,11,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step447967
  decide +kernel

theorem step423340 : Forces 13 101 15 [1,5,10,0,4,8,13,11,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step440700
  decide +kernel

theorem step386175 : Forces 13 101 14 [1,5,10,0,4,8,13,11,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step423340
  decide +kernel

theorem step386176 : Forces 13 101 14 [1,5,10,0,4,8,0,11,3,13,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316634 : Forces 13 101 13 [1,5,10,0,4,8,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step386173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386174⟩, True.intro⟩, True.intro⟩, step386175⟩, True.intro⟩, True.intro⟩, step386176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223144 : Forces 13 101 12 [1,5,10,0,4,8,0,11,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316634
  decide +kernel

theorem step223145 : Forces 13 101 12 [1,5,10,0,4,8,0,0,3,11,7,2] [] Required := by
  refine priced 10001 [(667,p 0x1544739868a41842082102),(2000,p 0x134473982908),(666,p 0x133c73982908)] ?_
  decide +kernel

theorem step144704 : Forces 13 101 11 [1,5,10,0,4,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223142⟩, True.intro⟩, True.intro⟩, step223143⟩, step223144⟩, True.intro⟩, step223145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223146 : Forces 13 101 12 [1,5,0,10,4,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223147 : Forces 13 101 12 [1,5,11,10,4,8,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386177 : Forces 13 101 14 [1,5,0,10,4,8,11,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386178 : Forces 13 101 14 [1,5,13,10,4,8,11,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step386179 : Forces 13 101 14 [1,5,0,10,4,8,11,13,3,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step386180 : Forces 13 101 14 [1,5,0,10,4,8,11,0,3,13,7,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step316635 : Forces 13 101 13 [1,5,0,10,4,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386179⟩, True.intro⟩, step386180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223148 : Forces 13 101 12 [1,5,0,10,4,8,11,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316635
  decide +kernel

theorem step223149 : Forces 13 101 12 [1,5,0,10,4,8,0,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223150 : Forces 13 101 12 [1,5,0,10,4,8,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144705 : Forces 13 101 11 [1,5,0,10,4,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223148⟩, step223149⟩, True.intro⟩, step223150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223151 : Forces 13 101 12 [1,5,0,0,4,8,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386181 : Forces 13 101 14 [1,5,11,0,4,8,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386182 : Forces 13 101 14 [1,5,11,13,4,8,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step386183 : Forces 13 101 14 [1,5,11,0,4,8,10,13,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step386184 : Forces 13 101 14 [1,5,11,0,4,8,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316636 : Forces 13 101 13 [1,5,11,0,4,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386183⟩, True.intro⟩, step386184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223152 : Forces 13 101 12 [1,5,11,0,4,8,10,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316636
  decide +kernel

theorem step386185 : Forces 13 101 14 [1,5,0,11,4,8,10,0,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386186 : Forces 13 101 14 [1,5,13,11,4,8,10,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386187 : Forces 13 101 14 [1,5,0,11,4,8,10,13,3,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step386188 : Forces 13 101 14 [1,5,0,11,4,8,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316637 : Forces 13 101 13 [1,5,0,11,4,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step386185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386187⟩, True.intro⟩, step386188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223153 : Forces 13 101 12 [1,5,0,11,4,8,10,0,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316637
  decide +kernel

theorem step386189 : Forces 13 101 14 [1,5,0,0,4,8,10,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step386190 : Forces 13 101 14 [1,5,13,0,4,8,10,11,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386191 : Forces 13 101 14 [1,5,0,13,4,8,10,11,3,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step386192 : Forces 13 101 14 [1,5,0,0,4,8,10,11,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316638 : Forces 13 101 13 [1,5,0,0,4,8,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step386189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386190⟩, step386191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223154 : Forces 13 101 12 [1,5,0,0,4,8,10,11,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316638
  decide +kernel

theorem step223155 : Forces 13 101 12 [1,5,0,0,4,8,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144706 : Forces 13 101 11 [1,5,0,0,4,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223152⟩, step223153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223154⟩, True.intro⟩, step223155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223156 : Forces 13 101 12 [1,5,0,0,4,8,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step423341 : Forces 13 101 15 [1,5,11,0,4,8,0,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423342 : Forces 13 101 15 [1,5,11,14,4,8,0,10,3,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step440701 : Forces 13 101 16 [1,5,11,0,4,8,14,10,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440702 : Forces 13 101 16 [1,5,11,15,4,8,14,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440703 : Forces 13 101 16 [1,5,11,0,4,8,14,10,3,15,7,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step423343 : Forces 13 101 15 [1,5,11,0,4,8,14,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step440701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423344 : Forces 13 101 15 [1,5,11,0,4,8,0,10,3,14,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step386193 : Forces 13 101 14 [1,5,11,0,4,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step423341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423342⟩, True.intro⟩, True.intro⟩, step423343⟩, True.intro⟩, True.intro⟩, step423344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316639 : Forces 13 101 13 [1,5,11,0,4,8,0,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step386193
  decide +kernel

theorem step223157 : Forces 13 101 12 [1,5,11,0,4,8,0,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step316639
  decide +kernel

theorem step223158 : Forces 13 101 12 [1,5,0,11,4,8,0,10,3,0,7,2] [] Required := by
  refine priced 9999 [(727,p 0xc98a48c520a92730939439c834618830c2),(182,p 0xc98a48c520a92730939439c82c418820c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step223159 : Forces 13 101 12 [1,5,0,0,4,8,11,10,3,0,7,2] [] Required := by
  refine priced 10002 [(877,p 0x326292314814a38f34518828c2),(176,p 0x19314914a40b1c318818c2),(701,p 0x18c6)] ?_
  decide +kernel

theorem step223160 : Forces 13 101 12 [1,5,0,0,4,8,0,10,3,11,7,2] [] Required := by
  refine priced 10001 [(1429,p 0x131ce60e728d24318818c2),(1428,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step144707 : Forces 13 101 11 [1,5,0,0,4,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step223156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223157⟩, step223158⟩, True.intro⟩, True.intro⟩, step223159⟩, True.intro⟩, True.intro⟩, step223160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144708 : Forces 13 101 11 [1,5,0,0,4,8,0,0,3,10,7,2] [] Required := by
  refine priced 9999 [(1176,p 0x5531ce60e728d24318818c2),(589,p 0x54f1ce60e728d1c318818c2),(588,p 0x4cf1ce60e728d1c318818c2),(588,p 0x98e738d1c318818c2)] ?_
  decide +kernel

theorem step83714 : Forces 13 101 10 [1,5,0,0,4,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144704⟩, step144705⟩, True.intro⟩, True.intro⟩, step144706⟩, step144707⟩, True.intro⟩, step144708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40255 : Forces 13 101 9 [1,5,0,0,4,8,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83714
  decide +kernel

theorem step144709 : Forces 13 101 11 [1,5,0,0,4,0,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223161 : Forces 13 101 12 [1,5,10,0,4,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223162 : Forces 13 101 12 [1,5,10,11,4,0,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step223163 : Forces 13 101 12 [1,5,10,0,4,11,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step316640 : Forces 13 101 13 [1,5,10,0,4,0,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step316641 : Forces 13 101 13 [1,5,10,12,4,0,8,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step316642 : Forces 13 101 13 [1,5,10,0,4,12,8,11,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316643 : Forces 13 101 13 [1,5,10,0,4,0,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step223164 : Forces 13 101 12 [1,5,10,0,4,0,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step316640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316641⟩, True.intro⟩, step316642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223165 : Forces 13 101 12 [1,5,10,0,4,0,8,0,3,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144710 : Forces 13 101 11 [1,5,10,0,4,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223162⟩, True.intro⟩, step223163⟩, True.intro⟩, step223164⟩, True.intro⟩, step223165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223166 : Forces 13 101 12 [1,5,0,10,4,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223167 : Forces 13 101 12 [1,5,11,10,4,0,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step316644 : Forces 13 101 13 [1,5,0,10,4,11,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316645 : Forces 13 101 13 [1,5,12,10,4,11,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step316646 : Forces 13 101 13 [1,5,0,10,4,11,8,12,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316647 : Forces 13 101 13 [1,5,0,10,4,11,8,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step223168 : Forces 13 101 12 [1,5,0,10,4,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316646⟩, True.intro⟩, step316647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223169 : Forces 13 101 12 [1,5,0,10,4,0,8,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223170 : Forces 13 101 12 [1,5,0,10,4,0,8,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144711 : Forces 13 101 11 [1,5,0,10,4,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223167⟩, True.intro⟩, True.intro⟩, step223168⟩, True.intro⟩, step223169⟩, True.intro⟩, step223170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223171 : Forces 13 101 12 [1,5,0,0,4,10,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316648 : Forces 13 101 13 [1,5,11,0,4,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316649 : Forces 13 101 13 [1,5,11,12,4,10,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step386194 : Forces 13 101 14 [1,5,11,0,4,10,8,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step386195 : Forces 13 101 14 [1,5,11,13,4,10,8,12,3,0,7,2] [] Required := by
  refine collision 1 5 5 9 33 ?_
  decide +kernel

theorem step386196 : Forces 13 101 14 [1,5,11,0,4,10,8,12,3,13,7,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step316650 : Forces 13 101 13 [1,5,11,0,4,10,8,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step386194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316651 : Forces 13 101 13 [1,5,11,0,4,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step223172 : Forces 13 101 12 [1,5,11,0,4,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316650⟩, True.intro⟩, step316651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316652 : Forces 13 101 13 [1,5,0,11,4,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316653 : Forces 13 101 13 [1,5,12,11,4,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step316654 : Forces 13 101 13 [1,5,0,11,4,10,8,12,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316655 : Forces 13 101 13 [1,5,0,11,4,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step223173 : Forces 13 101 12 [1,5,0,11,4,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step316652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316654⟩, True.intro⟩, step316655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223174 : Forces 13 101 12 [1,5,0,0,4,10,8,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223175 : Forces 13 101 12 [1,5,0,0,4,10,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144712 : Forces 13 101 11 [1,5,0,0,4,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step223171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223172⟩, step223173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223174⟩, True.intro⟩, step223175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144713 : Forces 13 101 11 [1,5,0,0,4,0,8,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step223176 : Forces 13 101 12 [1,5,0,0,4,0,8,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223177 : Forces 13 101 12 [1,5,11,0,4,0,8,0,3,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step316656 : Forces 13 101 13 [1,5,0,11,4,0,8,0,3,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316657 : Forces 13 101 13 [1,5,12,11,4,0,8,0,3,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step316658 : Forces 13 101 13 [1,5,0,11,4,12,8,0,3,10,7,2] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step316659 : Forces 13 101 13 [1,5,0,11,4,0,8,12,3,10,7,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step223178 : Forces 13 101 12 [1,5,0,11,4,0,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step316656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316657⟩, True.intro⟩, True.intro⟩, step316658⟩, True.intro⟩, step316659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223179 : Forces 13 101 12 [1,5,0,0,4,11,8,0,3,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step223180 : Forces 13 101 12 [1,5,0,0,4,0,8,11,3,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144714 : Forces 13 101 11 [1,5,0,0,4,0,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step223176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223177⟩, step223178⟩, True.intro⟩, step223179⟩, True.intro⟩, step223180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83715 : Forces 13 101 10 [1,5,0,0,4,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144710⟩, step144711⟩, True.intro⟩, step144712⟩, True.intro⟩, step144713⟩, True.intro⟩, step144714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40256 : Forces 13 101 9 [1,5,0,0,4,0,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83715
  decide +kernel

theorem step40257 : Forces 13 101 9 [1,5,0,0,4,0,0,8,3,0,7,2] [] Required := by
  refine priced 10004 [(114,p 0x32629231482a992629134618830c2),(227,p 0x32629231482a992628d34518828c2),(454,p 0x32629231482a992628d2c518828c2),(228,p 0x326292314826990628d2c518828c2),(227,p 0x631818c6)] ?_
  decide +kernel

theorem step40258 : Forces 13 101 9 [1,5,0,0,4,0,0,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18145 : Forces 13 101 8 [1,5,0,0,4,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40253⟩, step40254⟩, True.intro⟩, step40255⟩, step40256⟩, step40257⟩, True.intro⟩, step40258⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
