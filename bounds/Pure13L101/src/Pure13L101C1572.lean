import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42246 : Forces 13 101 9 [1,0,0,4,7,0,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step149257 : Forces 13 101 11 [1,8,0,4,7,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step149258 : Forces 13 101 11 [1,8,10,4,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step320922 : Forces 13 101 13 [1,8,0,4,7,10,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step320923 : Forces 13 101 13 [1,8,12,4,7,10,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step388808 : Forces 13 101 14 [1,8,0,4,7,10,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388809 : Forces 13 101 14 [1,8,13,4,7,10,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step425271 : Forces 13 101 15 [1,8,0,4,7,10,12,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425272 : Forces 13 101 15 [1,8,14,4,7,10,12,13,6,0,3,2] [] Required := by
  refine collision 2 5 6 8 25 ?_
  decide +kernel

theorem step425273 : Forces 13 101 15 [1,8,0,4,7,10,12,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388810 : Forces 13 101 14 [1,8,0,4,7,10,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step425271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388811 : Forces 13 101 14 [1,8,0,4,7,10,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step320924 : Forces 13 101 13 [1,8,0,4,7,10,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388810⟩, True.intro⟩, step388811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388812 : Forces 13 101 14 [1,8,0,4,7,10,0,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388813 : Forces 13 101 14 [1,8,13,4,7,10,0,12,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step425274 : Forces 13 101 15 [1,8,0,4,7,10,13,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425275 : Forces 13 101 15 [1,8,14,4,7,10,13,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step425276 : Forces 13 101 15 [1,8,0,4,7,10,13,12,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388814 : Forces 13 101 14 [1,8,0,4,7,10,13,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388815 : Forces 13 101 14 [1,8,0,4,7,10,0,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320925 : Forces 13 101 13 [1,8,0,4,7,10,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step388812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388814⟩, True.intro⟩, True.intro⟩, step388815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320926 : Forces 13 101 13 [1,8,0,4,7,10,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227590 : Forces 13 101 12 [1,8,0,4,7,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320924⟩, step320925⟩, True.intro⟩, step320926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149259 : Forces 13 101 11 [1,8,0,4,7,10,0,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227590
  decide +kernel

theorem step320927 : Forces 13 101 13 [1,8,0,4,7,0,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320928 : Forces 13 101 13 [1,8,12,4,7,0,10,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388816 : Forces 13 101 14 [1,8,0,4,7,12,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388817 : Forces 13 101 14 [1,8,13,4,7,12,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step388818 : Forces 13 101 14 [1,8,0,4,7,12,10,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388819 : Forces 13 101 14 [1,8,0,4,7,12,10,0,6,13,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step320929 : Forces 13 101 13 [1,8,0,4,7,12,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388818⟩, True.intro⟩, step388819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388820 : Forces 13 101 14 [1,8,0,4,7,0,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388821 : Forces 13 101 14 [1,8,13,4,7,0,10,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425277 : Forces 13 101 15 [1,8,0,4,7,13,10,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425278 : Forces 13 101 15 [1,8,14,4,7,13,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step425279 : Forces 13 101 15 [1,8,0,4,7,13,10,12,6,14,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step388822 : Forces 13 101 14 [1,8,0,4,7,13,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388823 : Forces 13 101 14 [1,8,0,4,7,0,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320930 : Forces 13 101 13 [1,8,0,4,7,0,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step388820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388821⟩, True.intro⟩, True.intro⟩, step388822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388824 : Forces 13 101 14 [1,8,0,4,7,0,10,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388825 : Forces 13 101 14 [1,8,13,4,7,0,10,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388826 : Forces 13 101 14 [1,8,0,4,7,13,10,0,6,12,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step388827 : Forces 13 101 14 [1,8,0,4,7,0,10,13,6,12,3,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step320931 : Forces 13 101 13 [1,8,0,4,7,0,10,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step388824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388825⟩, True.intro⟩, True.intro⟩, step388826⟩, True.intro⟩, step388827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227591 : Forces 13 101 12 [1,8,0,4,7,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320928⟩, True.intro⟩, True.intro⟩, step320929⟩, True.intro⟩, step320930⟩, True.intro⟩, step320931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149260 : Forces 13 101 11 [1,8,0,4,7,0,10,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227591
  decide +kernel

theorem step320932 : Forces 13 101 13 [1,8,0,4,7,0,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step320933 : Forces 13 101 13 [1,8,12,4,7,0,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step388828 : Forces 13 101 14 [1,8,0,4,7,12,0,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388829 : Forces 13 101 14 [1,8,13,4,7,12,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step388830 : Forces 13 101 14 [1,8,0,4,7,12,13,10,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388831 : Forces 13 101 14 [1,8,0,4,7,12,0,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step320934 : Forces 13 101 13 [1,8,0,4,7,12,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step388828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388830⟩, True.intro⟩, True.intro⟩, step388831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388832 : Forces 13 101 14 [1,8,0,4,7,0,12,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388833 : Forces 13 101 14 [1,8,13,4,7,0,12,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425280 : Forces 13 101 15 [1,8,0,4,7,13,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425281 : Forces 13 101 15 [1,8,14,4,7,13,12,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step425282 : Forces 13 101 15 [1,8,0,4,7,13,12,10,6,14,3,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step388834 : Forces 13 101 14 [1,8,0,4,7,13,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388835 : Forces 13 101 14 [1,8,0,4,7,0,12,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step320935 : Forces 13 101 13 [1,8,0,4,7,0,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step388832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388833⟩, True.intro⟩, True.intro⟩, step388834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320936 : Forces 13 101 13 [1,8,0,4,7,0,0,10,6,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x133c731431882c418820c2)] ?_
  decide +kernel

theorem step227592 : Forces 13 101 12 [1,8,0,4,7,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320933⟩, True.intro⟩, True.intro⟩, step320934⟩, step320935⟩, True.intro⟩, True.intro⟩, step320936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149261 : Forces 13 101 11 [1,8,0,4,7,0,0,10,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227592
  decide +kernel

theorem step149262 : Forces 13 101 11 [1,8,0,4,7,0,0,0,6,10,3,2] [] Required := by
  refine priced 25 [(2,p 0x65344731439882c518828c2),(1,p 0x4d13c731431882c418820c2),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step87400 : Forces 13 101 10 [1,8,0,4,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149258⟩, True.intro⟩, True.intro⟩, step149259⟩, step149260⟩, step149261⟩, True.intro⟩, step149262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42247 : Forces 13 101 9 [1,8,0,4,7,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87400
  decide +kernel

theorem step42248 : Forces 13 101 9 [1,0,8,4,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step87401 : Forces 13 101 10 [1,0,0,4,7,8,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step320937 : Forces 13 101 13 [1,9,0,4,7,8,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step320938 : Forces 13 101 13 [1,9,12,4,7,8,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step388836 : Forces 13 101 14 [1,9,0,4,7,8,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388837 : Forces 13 101 14 [1,9,13,4,7,8,12,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step388838 : Forces 13 101 14 [1,9,0,4,7,8,12,13,6,0,3,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step388839 : Forces 13 101 14 [1,9,0,4,7,8,12,0,6,13,3,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step320939 : Forces 13 101 13 [1,9,0,4,7,8,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388838⟩, True.intro⟩, step388839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320940 : Forces 13 101 13 [1,9,0,4,7,8,0,12,6,0,3,2] [] Required := by
  refine priced 42 [(4,p 0xc98a48c520992730839439c834518828c2),(1,p 0x3262923c739820c6)] ?_
  decide +kernel

theorem step320941 : Forces 13 101 13 [1,9,0,4,7,8,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step227593 : Forces 13 101 12 [1,9,0,4,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320939⟩, step320940⟩, True.intro⟩, step320941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149263 : Forces 13 101 11 [1,9,0,4,7,8,0,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227593
  decide +kernel

theorem step87402 : Forces 13 101 10 [1,9,0,4,7,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149263
  decide +kernel

theorem step87403 : Forces 13 101 10 [1,0,9,4,7,8,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step87404 : Forces 13 101 10 [1,0,0,4,7,8,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87405 : Forces 13 101 10 [1,0,0,4,7,8,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step87406 : Forces 13 101 10 [1,0,0,4,7,8,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step42249 : Forces 13 101 9 [1,0,0,4,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87402⟩, step87403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87404⟩, step87405⟩, True.intro⟩, step87406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87407 : Forces 13 101 10 [1,0,0,4,7,0,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step320942 : Forces 13 101 13 [1,9,0,4,7,0,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320943 : Forces 13 101 13 [1,9,12,4,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388840 : Forces 13 101 14 [1,9,0,4,7,12,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388841 : Forces 13 101 14 [1,9,13,4,7,12,8,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step388842 : Forces 13 101 14 [1,9,0,4,7,12,8,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388843 : Forces 13 101 14 [1,9,0,4,7,12,8,0,6,13,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step320944 : Forces 13 101 13 [1,9,0,4,7,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388842⟩, True.intro⟩, step388843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388844 : Forces 13 101 14 [1,9,0,4,7,0,8,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388845 : Forces 13 101 14 [1,9,13,4,7,0,8,12,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step388846 : Forces 13 101 14 [1,9,0,4,7,13,8,12,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step388847 : Forces 13 101 14 [1,9,0,4,7,0,8,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320945 : Forces 13 101 13 [1,9,0,4,7,0,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step388844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388845⟩, True.intro⟩, True.intro⟩, step388846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388848 : Forces 13 101 14 [1,9,0,4,7,0,8,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388849 : Forces 13 101 14 [1,9,13,4,7,0,8,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388850 : Forces 13 101 14 [1,9,0,4,7,13,8,0,6,12,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step388851 : Forces 13 101 14 [1,9,0,4,7,0,8,13,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step320946 : Forces 13 101 13 [1,9,0,4,7,0,8,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step388848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388849⟩, True.intro⟩, True.intro⟩, step388850⟩, True.intro⟩, step388851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227594 : Forces 13 101 12 [1,9,0,4,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320943⟩, True.intro⟩, True.intro⟩, step320944⟩, True.intro⟩, step320945⟩, True.intro⟩, step320946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149264 : Forces 13 101 11 [1,9,0,4,7,0,8,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227594
  decide +kernel

theorem step87408 : Forces 13 101 10 [1,9,0,4,7,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149264
  decide +kernel

theorem step87409 : Forces 13 101 10 [1,0,9,4,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87410 : Forces 13 101 10 [1,0,0,4,7,9,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87411 : Forces 13 101 10 [1,0,0,4,7,0,8,9,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87412 : Forces 13 101 10 [1,0,0,4,7,0,8,0,6,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42250 : Forces 13 101 9 [1,0,0,4,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87408⟩, step87409⟩, True.intro⟩, True.intro⟩, step87410⟩, True.intro⟩, step87411⟩, True.intro⟩, step87412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42251 : Forces 13 101 9 [1,0,0,4,7,0,0,8,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42252 : Forces 13 101 9 [1,0,0,4,7,0,0,0,6,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19117 : Forces 13 101 8 [1,0,0,4,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42247⟩, step42248⟩, True.intro⟩, True.intro⟩, step42249⟩, step42250⟩, step42251⟩, True.intro⟩, step42252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42253 : Forces 13 101 9 [1,0,0,4,0,7,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step149265 : Forces 13 101 11 [1,8,0,4,0,7,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227595 : Forces 13 101 12 [1,8,10,4,0,7,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step227596 : Forces 13 101 12 [1,8,10,4,11,7,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step227597 : Forces 13 101 12 [1,8,10,4,0,7,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step320947 : Forces 13 101 13 [1,8,10,4,0,7,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320948 : Forces 13 101 13 [1,8,10,4,12,7,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320949 : Forces 13 101 13 [1,8,10,4,0,7,12,11,6,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step320950 : Forces 13 101 13 [1,8,10,4,0,7,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227598 : Forces 13 101 12 [1,8,10,4,0,7,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320948⟩, True.intro⟩, step320949⟩, True.intro⟩, True.intro⟩, step320950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227599 : Forces 13 101 12 [1,8,10,4,0,7,0,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149266 : Forces 13 101 11 [1,8,10,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227596⟩, True.intro⟩, step227597⟩, step227598⟩, True.intro⟩, step227599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227600 : Forces 13 101 12 [1,8,0,4,10,7,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227601 : Forces 13 101 12 [1,8,11,4,10,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step320951 : Forces 13 101 13 [1,8,0,4,10,7,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320952 : Forces 13 101 13 [1,8,12,4,10,7,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step320953 : Forces 13 101 13 [1,8,0,4,10,7,11,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step320954 : Forces 13 101 13 [1,8,0,4,10,7,11,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227602 : Forces 13 101 12 [1,8,0,4,10,7,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320953⟩, True.intro⟩, step320954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227603 : Forces 13 101 12 [1,8,0,4,10,7,0,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step227604 : Forces 13 101 12 [1,8,0,4,10,7,0,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149267 : Forces 13 101 11 [1,8,0,4,10,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227602⟩, step227603⟩, True.intro⟩, step227604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227605 : Forces 13 101 12 [1,8,0,4,0,7,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320955 : Forces 13 101 13 [1,8,11,4,0,7,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320956 : Forces 13 101 13 [1,8,11,4,12,7,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388852 : Forces 13 101 14 [1,8,11,4,0,7,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388853 : Forces 13 101 14 [1,8,11,4,13,7,10,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step388854 : Forces 13 101 14 [1,8,11,4,0,7,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320957 : Forces 13 101 13 [1,8,11,4,0,7,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step388852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320958 : Forces 13 101 13 [1,8,11,4,0,7,10,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227606 : Forces 13 101 12 [1,8,11,4,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320956⟩, True.intro⟩, True.intro⟩, step320957⟩, True.intro⟩, step320958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320959 : Forces 13 101 13 [1,8,0,4,11,7,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320960 : Forces 13 101 13 [1,8,12,4,11,7,10,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step320961 : Forces 13 101 13 [1,8,0,4,11,7,10,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320962 : Forces 13 101 13 [1,8,0,4,11,7,10,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227607 : Forces 13 101 12 [1,8,0,4,11,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320961⟩, True.intro⟩, step320962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227608 : Forces 13 101 12 [1,8,0,4,0,7,10,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227609 : Forces 13 101 12 [1,8,0,4,0,7,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step149268 : Forces 13 101 11 [1,8,0,4,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227606⟩, True.intro⟩, step227607⟩, True.intro⟩, True.intro⟩, step227608⟩, True.intro⟩, step227609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227610 : Forces 13 101 12 [1,8,0,4,0,7,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320963 : Forces 13 101 13 [1,8,11,4,0,7,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320964 : Forces 13 101 13 [1,8,11,4,12,7,0,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320965 : Forces 13 101 13 [1,8,11,4,0,7,12,10,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320966 : Forces 13 101 13 [1,8,11,4,0,7,0,10,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227611 : Forces 13 101 12 [1,8,11,4,0,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320964⟩, True.intro⟩, step320965⟩, True.intro⟩, True.intro⟩, step320966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320967 : Forces 13 101 13 [1,8,0,4,11,7,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320968 : Forces 13 101 13 [1,8,12,4,11,7,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320969 : Forces 13 101 13 [1,8,0,4,11,7,12,10,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step320970 : Forces 13 101 13 [1,8,0,4,11,7,0,10,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227612 : Forces 13 101 12 [1,8,0,4,11,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320969⟩, True.intro⟩, True.intro⟩, step320970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320971 : Forces 13 101 13 [1,8,0,4,0,7,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320972 : Forces 13 101 13 [1,8,12,4,0,7,11,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320973 : Forces 13 101 13 [1,8,0,4,12,7,11,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320974 : Forces 13 101 13 [1,8,0,4,0,7,11,10,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step227613 : Forces 13 101 12 [1,8,0,4,0,7,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320972⟩, True.intro⟩, step320973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227614 : Forces 13 101 12 [1,8,0,4,0,7,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149269 : Forces 13 101 11 [1,8,0,4,0,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step227610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227611⟩, True.intro⟩, step227612⟩, True.intro⟩, step227613⟩, True.intro⟩, True.intro⟩, step227614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149270 : Forces 13 101 11 [1,8,0,4,0,7,0,0,6,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x65320e61e39482c418820c2),(1,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step87413 : Forces 13 101 10 [1,8,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149266⟩, True.intro⟩, step149267⟩, True.intro⟩, step149268⟩, step149269⟩, True.intro⟩, step149270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42254 : Forces 13 101 9 [1,8,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87413
  decide +kernel

theorem step42255 : Forces 13 101 9 [1,0,8,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(67,p 0x32629265324e61e394818a3162882),(66,p 0x32629255324e61e394818a3162882),(67,p 0x32629255324e61e314818a3162882),(867,p 0x32629255324e61e314818a3122082),(400,p 0x3262924d320e61a314814a3122082),(400,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step87414 : Forces 13 101 10 [1,0,0,4,8,7,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step227615 : Forces 13 101 12 [1,9,0,4,8,7,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227616 : Forces 13 101 12 [1,9,11,4,8,7,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step388855 : Forces 13 101 14 [1,9,0,4,8,7,11,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388856 : Forces 13 101 14 [1,9,13,4,8,7,11,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step388857 : Forces 13 101 14 [1,9,0,4,8,7,11,13,6,0,3,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step388858 : Forces 13 101 14 [1,9,0,4,8,7,11,0,6,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320975 : Forces 13 101 13 [1,9,0,4,8,7,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step388855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388857⟩, True.intro⟩, step388858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227617 : Forces 13 101 12 [1,9,0,4,8,7,11,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320975
  decide +kernel

theorem step227618 : Forces 13 101 12 [1,9,0,4,8,7,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step227619 : Forces 13 101 12 [1,9,0,4,8,7,0,0,6,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step149271 : Forces 13 101 11 [1,9,0,4,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227617⟩, step227618⟩, True.intro⟩, step227619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87415 : Forces 13 101 10 [1,9,0,4,8,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149271
  decide +kernel

theorem step87416 : Forces 13 101 10 [1,0,9,4,8,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step87417 : Forces 13 101 10 [1,0,0,4,8,7,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87418 : Forces 13 101 10 [1,0,0,4,8,7,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step87419 : Forces 13 101 10 [1,0,0,4,8,7,0,0,6,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42256 : Forces 13 101 9 [1,0,0,4,8,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87415⟩, step87416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87417⟩, step87418⟩, True.intro⟩, step87419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87420 : Forces 13 101 10 [1,0,0,4,0,7,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step227620 : Forces 13 101 12 [1,9,0,4,0,7,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step227621 : Forces 13 101 12 [1,9,11,4,0,7,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step227622 : Forces 13 101 12 [1,9,0,4,11,7,8,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step320976 : Forces 13 101 13 [1,9,0,4,0,7,8,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320977 : Forces 13 101 13 [1,9,12,4,0,7,8,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320978 : Forces 13 101 13 [1,9,0,4,12,7,8,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step320979 : Forces 13 101 13 [1,9,0,4,0,7,8,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227623 : Forces 13 101 12 [1,9,0,4,0,7,8,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320977⟩, True.intro⟩, step320978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320980 : Forces 13 101 13 [1,9,0,4,0,7,8,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320981 : Forces 13 101 13 [1,9,12,4,0,7,8,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320982 : Forces 13 101 13 [1,9,0,4,12,7,8,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320983 : Forces 13 101 13 [1,9,0,4,0,7,8,12,6,11,3,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step227624 : Forces 13 101 12 [1,9,0,4,0,7,8,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step320980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320981⟩, True.intro⟩, step320982⟩, True.intro⟩, True.intro⟩, step320983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149272 : Forces 13 101 11 [1,9,0,4,0,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227621⟩, True.intro⟩, step227622⟩, True.intro⟩, True.intro⟩, step227623⟩, True.intro⟩, step227624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87421 : Forces 13 101 10 [1,9,0,4,0,7,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149272
  decide +kernel

theorem step87422 : Forces 13 101 10 [1,0,9,4,0,7,8,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87423 : Forces 13 101 10 [1,0,0,4,9,7,8,0,6,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87424 : Forces 13 101 10 [1,0,0,4,0,7,8,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87425 : Forces 13 101 10 [1,0,0,4,0,7,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step42257 : Forces 13 101 9 [1,0,0,4,0,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87421⟩, step87422⟩, True.intro⟩, step87423⟩, True.intro⟩, True.intro⟩, step87424⟩, True.intro⟩, step87425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87426 : Forces 13 101 10 [1,0,0,4,0,7,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step227625 : Forces 13 101 12 [1,9,0,4,0,7,0,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320984 : Forces 13 101 13 [1,9,11,4,0,7,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320985 : Forces 13 101 13 [1,9,11,4,12,7,0,8,6,0,3,2] [] Required := by
  refine priced 42 [(4,p 0xc98a48c520992730839439c8),(1,p 0x1931491e39cc)] ?_
  decide +kernel

theorem step320986 : Forces 13 101 13 [1,9,11,4,0,7,12,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step320987 : Forces 13 101 13 [1,9,11,4,0,7,0,8,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227626 : Forces 13 101 12 [1,9,11,4,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step320984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320985⟩, True.intro⟩, step320986⟩, True.intro⟩, True.intro⟩, step320987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227627 : Forces 13 101 12 [1,9,0,4,11,7,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step320988 : Forces 13 101 13 [1,9,0,4,0,7,11,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320989 : Forces 13 101 13 [1,9,12,4,0,7,11,8,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320990 : Forces 13 101 13 [1,9,0,4,12,7,11,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step320991 : Forces 13 101 13 [1,9,0,4,0,7,11,8,6,12,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step227628 : Forces 13 101 12 [1,9,0,4,0,7,11,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step320988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320989⟩, True.intro⟩, step320990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227629 : Forces 13 101 12 [1,9,0,4,0,7,0,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149273 : Forces 13 101 11 [1,9,0,4,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step227625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227626⟩, True.intro⟩, step227627⟩, True.intro⟩, step227628⟩, True.intro⟩, True.intro⟩, step227629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87427 : Forces 13 101 10 [1,9,0,4,0,7,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149273
  decide +kernel

theorem step149274 : Forces 13 101 11 [1,0,9,4,0,7,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step320992 : Forces 13 101 13 [1,10,9,4,0,7,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320993 : Forces 13 101 13 [1,10,9,4,12,7,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320994 : Forces 13 101 13 [1,10,9,4,0,7,12,8,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step320995 : Forces 13 101 13 [1,10,9,4,0,7,0,8,6,12,3,2] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step227630 : Forces 13 101 12 [1,10,9,4,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step320992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320993⟩, True.intro⟩, step320994⟩, True.intro⟩, True.intro⟩, step320995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149275 : Forces 13 101 11 [1,10,9,4,0,7,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227630
  decide +kernel

theorem step149276 : Forces 13 101 11 [1,0,9,4,10,7,0,8,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step227631 : Forces 13 101 12 [1,0,9,4,0,7,10,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227632 : Forces 13 101 12 [1,11,9,4,0,7,10,8,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step227633 : Forces 13 101 12 [1,0,9,4,11,7,10,8,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step227634 : Forces 13 101 12 [1,0,9,4,0,7,10,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149277 : Forces 13 101 11 [1,0,9,4,0,7,10,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step227631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227632⟩, True.intro⟩, True.intro⟩, step227633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149278 : Forces 13 101 11 [1,0,9,4,0,7,0,8,6,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step87428 : Forces 13 101 10 [1,0,9,4,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step149274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149275⟩, True.intro⟩, True.intro⟩, step149276⟩, True.intro⟩, step149277⟩, True.intro⟩, True.intro⟩, step149278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87429 : Forces 13 101 10 [1,0,0,4,9,7,0,8,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step149279 : Forces 13 101 11 [1,0,0,4,0,7,9,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320996 : Forces 13 101 13 [1,10,0,4,0,7,9,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320997 : Forces 13 101 13 [1,10,12,4,0,7,9,8,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step320998 : Forces 13 101 13 [1,10,0,4,12,7,9,8,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step320999 : Forces 13 101 13 [1,10,0,4,0,7,9,8,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227635 : Forces 13 101 12 [1,10,0,4,0,7,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step320996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320997⟩, True.intro⟩, step320998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149280 : Forces 13 101 11 [1,10,0,4,0,7,9,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227635
  decide +kernel

theorem step149281 : Forces 13 101 11 [1,0,10,4,0,7,9,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step149282 : Forces 13 101 11 [1,0,0,4,10,7,9,8,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step149283 : Forces 13 101 11 [1,0,0,4,0,7,9,8,6,10,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step87430 : Forces 13 101 10 [1,0,0,4,0,7,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step149279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149280⟩, step149281⟩, True.intro⟩, step149282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87431 : Forces 13 101 10 [1,0,0,4,0,7,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42258 : Forces 13 101 9 [1,0,0,4,0,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step87426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87427⟩, step87428⟩, True.intro⟩, step87429⟩, True.intro⟩, step87430⟩, True.intro⟩, True.intro⟩, step87431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42259 : Forces 13 101 9 [1,0,0,4,0,7,0,0,6,8,3,2] [] Required := by
  refine priced 10002 [(63,p 0xca641cc3c72906922082),(755,p 0xca641cc3c72905922082),(63,p 0x9a641cc3c62905922082),(566,p 0x9a641cc3c62904922082),(62,p 0x99e39cc3462904922082),(189,p 0x2278e730d18a40a1082)] ?_
  decide +kernel

theorem step19118 : Forces 13 101 8 [1,0,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42254⟩, step42255⟩, True.intro⟩, step42256⟩, True.intro⟩, step42257⟩, step42258⟩, True.intro⟩, step42259⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
