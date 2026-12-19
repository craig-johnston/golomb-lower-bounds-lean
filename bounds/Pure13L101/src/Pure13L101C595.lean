import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63514 : Forces 13 101 10 [1,7,0,0,3,0,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step117292 : Forces 13 101 11 [1,7,9,0,3,0,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step117293 : Forces 13 101 11 [1,7,9,10,3,0,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step187049 : Forces 13 101 12 [1,7,9,0,3,10,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187050 : Forces 13 101 12 [1,7,9,11,3,10,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275296 : Forces 13 101 13 [1,7,9,0,3,10,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275297 : Forces 13 101 13 [1,7,9,12,3,10,11,0,5,0,2,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step275298 : Forces 13 101 13 [1,7,9,0,3,10,11,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275299 : Forces 13 101 13 [1,7,9,0,3,10,11,0,5,12,2,4] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step187051 : Forces 13 101 12 [1,7,9,0,3,10,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275298⟩, True.intro⟩, step275299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187052 : Forces 13 101 12 [1,7,9,0,3,10,0,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187053 : Forces 13 101 12 [1,7,9,0,3,10,0,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117294 : Forces 13 101 11 [1,7,9,0,3,10,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187050⟩, True.intro⟩, True.intro⟩, step187051⟩, step187052⟩, True.intro⟩, step187053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187054 : Forces 13 101 12 [1,7,9,0,3,0,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187055 : Forces 13 101 12 [1,7,9,11,3,0,10,0,5,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step275300 : Forces 13 101 13 [1,7,9,0,3,11,10,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275301 : Forces 13 101 13 [1,7,9,12,3,11,10,0,5,0,2,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step275302 : Forces 13 101 13 [1,7,9,0,3,11,10,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275303 : Forces 13 101 13 [1,7,9,0,3,11,10,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187056 : Forces 13 101 12 [1,7,9,0,3,11,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275302⟩, True.intro⟩, step275303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187057 : Forces 13 101 12 [1,7,9,0,3,0,10,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187058 : Forces 13 101 12 [1,7,9,0,3,0,10,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117295 : Forces 13 101 11 [1,7,9,0,3,0,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187055⟩, True.intro⟩, step187056⟩, True.intro⟩, step187057⟩, True.intro⟩, step187058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187059 : Forces 13 101 12 [1,7,9,0,3,0,0,10,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step187060 : Forces 13 101 12 [1,7,9,11,3,0,0,10,5,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a4134473143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step275304 : Forces 13 101 13 [1,7,9,0,3,11,0,10,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275305 : Forces 13 101 13 [1,7,9,12,3,11,0,10,5,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step361125 : Forces 13 101 14 [1,7,9,0,3,11,12,10,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361126 : Forces 13 101 14 [1,7,9,13,3,11,12,10,5,0,2,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step361127 : Forces 13 101 14 [1,7,9,0,3,11,12,10,5,13,2,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step275306 : Forces 13 101 13 [1,7,9,0,3,11,12,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step361125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275307 : Forces 13 101 13 [1,7,9,0,3,11,0,10,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187061 : Forces 13 101 12 [1,7,9,0,3,11,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step275304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275305⟩, True.intro⟩, True.intro⟩, step275306⟩, True.intro⟩, True.intro⟩, step275307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187062 : Forces 13 101 12 [1,7,9,0,3,0,11,10,5,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step187063 : Forces 13 101 12 [1,7,9,0,3,0,0,10,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117296 : Forces 13 101 11 [1,7,9,0,3,0,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step187059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187060⟩, True.intro⟩, step187061⟩, step187062⟩, True.intro⟩, True.intro⟩, step187063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117297 : Forces 13 101 11 [1,7,9,0,3,0,0,0,5,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63515 : Forces 13 101 10 [1,7,9,0,3,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117293⟩, True.intro⟩, step117294⟩, step117295⟩, step117296⟩, True.intro⟩, step117297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63516 : Forces 13 101 10 [1,7,0,9,3,0,0,0,5,0,2,4] [] Required := by
  refine priced 9999 [(288,p 0x3262926574c9314398834518828c2),(481,p 0x3262926534c8314398834518828c2),(96,p 0x3262925d33c731439882c518828c2),(289,p 0x3262924d13c731431882c318818c2)] ?_
  decide +kernel

theorem step117298 : Forces 13 101 11 [1,7,0,0,3,9,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step187064 : Forces 13 101 12 [1,7,10,0,3,9,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187065 : Forces 13 101 12 [1,7,10,11,3,9,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step361128 : Forces 13 101 14 [1,7,10,0,3,9,11,0,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361129 : Forces 13 101 14 [1,7,10,13,3,9,11,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step361130 : Forces 13 101 14 [1,7,10,0,3,9,11,13,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361131 : Forces 13 101 14 [1,7,10,0,3,9,11,0,5,13,2,4] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step275308 : Forces 13 101 13 [1,7,10,0,3,9,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step361128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361130⟩, True.intro⟩, step361131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187066 : Forces 13 101 12 [1,7,10,0,3,9,11,0,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275308
  decide +kernel

theorem step361132 : Forces 13 101 14 [1,7,10,0,3,9,0,11,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361133 : Forces 13 101 14 [1,7,10,13,3,9,0,11,5,0,2,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step409982 : Forces 13 101 15 [1,7,10,0,3,9,13,11,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step409983 : Forces 13 101 15 [1,7,10,14,3,9,13,11,5,0,2,4] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step409984 : Forces 13 101 15 [1,7,10,0,3,9,13,11,5,14,2,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361134 : Forces 13 101 14 [1,7,10,0,3,9,13,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step409982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361135 : Forces 13 101 14 [1,7,10,0,3,9,0,11,5,13,2,4] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step275309 : Forces 13 101 13 [1,7,10,0,3,9,0,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step361132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361133⟩, True.intro⟩, True.intro⟩, step361134⟩, True.intro⟩, True.intro⟩, step361135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187067 : Forces 13 101 12 [1,7,10,0,3,9,0,11,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275309
  decide +kernel

theorem step187068 : Forces 13 101 12 [1,7,10,0,3,9,0,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117299 : Forces 13 101 11 [1,7,10,0,3,9,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187065⟩, True.intro⟩, True.intro⟩, step187066⟩, step187067⟩, True.intro⟩, step187068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117300 : Forces 13 101 11 [1,7,0,10,3,9,0,0,5,0,2,4] [] Required := by
  refine priced 9999 [(769,p 0x19314932992730939439c834518828c2),(257,p 0xc98a49344739839ca2c318818c2),(256,p 0xc98a49344739839ca24318818c2)] ?_
  decide +kernel

theorem step187069 : Forces 13 101 12 [1,7,0,0,3,9,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187070 : Forces 13 101 12 [1,7,11,0,3,9,10,0,5,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step187071 : Forces 13 101 12 [1,7,0,11,3,9,10,0,5,0,2,4] [] Required := by
  refine priced 10001 [(727,p 0x64c524c9283894184a0a34518828c2),(91,p 0x3262925c941c420c34518828c2),(455,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step187072 : Forces 13 101 12 [1,7,0,0,3,9,10,11,5,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step187073 : Forces 13 101 12 [1,7,0,0,3,9,10,0,5,11,2,4] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step117301 : Forces 13 101 11 [1,7,0,0,3,9,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187070⟩, step187071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187072⟩, True.intro⟩, step187073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187074 : Forces 13 101 12 [1,7,0,0,3,9,0,10,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step361136 : Forces 13 101 14 [1,7,11,0,3,9,0,10,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361137 : Forces 13 101 14 [1,7,11,13,3,9,0,10,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361138 : Forces 13 101 14 [1,7,11,0,3,9,13,10,5,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step361139 : Forces 13 101 14 [1,7,11,0,3,9,0,10,5,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275310 : Forces 13 101 13 [1,7,11,0,3,9,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step361136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361137⟩, True.intro⟩, True.intro⟩, step361138⟩, True.intro⟩, True.intro⟩, step361139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187075 : Forces 13 101 12 [1,7,11,0,3,9,0,10,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275310
  decide +kernel

theorem step187076 : Forces 13 101 12 [1,7,0,11,3,9,0,10,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step187077 : Forces 13 101 12 [1,7,0,0,3,9,11,10,5,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step187078 : Forces 13 101 12 [1,7,0,0,3,9,0,10,5,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step117302 : Forces 13 101 11 [1,7,0,0,3,9,0,10,5,0,2,4] [] Required := by
  refine splitGap ?_ step187074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187075⟩, step187076⟩, True.intro⟩, True.intro⟩, step187077⟩, True.intro⟩, True.intro⟩, step187078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117303 : Forces 13 101 11 [1,7,0,0,3,9,0,0,5,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63517 : Forces 13 101 10 [1,7,0,0,3,9,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117299⟩, step117300⟩, True.intro⟩, True.intro⟩, step117301⟩, step117302⟩, True.intro⟩, step117303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117304 : Forces 13 101 11 [1,7,0,0,3,0,9,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187079 : Forces 13 101 12 [1,7,10,0,3,0,9,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187080 : Forces 13 101 12 [1,7,10,11,3,0,9,0,5,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step275311 : Forces 13 101 13 [1,7,10,0,3,11,9,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275312 : Forces 13 101 13 [1,7,10,12,3,11,9,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step275313 : Forces 13 101 13 [1,7,10,0,3,11,9,12,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step275314 : Forces 13 101 13 [1,7,10,0,3,11,9,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187081 : Forces 13 101 12 [1,7,10,0,3,11,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275313⟩, True.intro⟩, step275314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187082 : Forces 13 101 12 [1,7,10,0,3,0,9,11,5,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step187083 : Forces 13 101 12 [1,7,10,0,3,0,9,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117305 : Forces 13 101 11 [1,7,10,0,3,0,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187080⟩, True.intro⟩, step187081⟩, True.intro⟩, step187082⟩, True.intro⟩, step187083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187084 : Forces 13 101 12 [1,7,0,10,3,0,9,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187085 : Forces 13 101 12 [1,7,11,10,3,0,9,0,5,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step275315 : Forces 13 101 13 [1,7,0,10,3,11,9,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275316 : Forces 13 101 13 [1,7,12,10,3,11,9,0,5,0,2,4] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step275317 : Forces 13 101 13 [1,7,0,10,3,11,9,12,5,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275318 : Forces 13 101 13 [1,7,0,10,3,11,9,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187086 : Forces 13 101 12 [1,7,0,10,3,11,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275317⟩, True.intro⟩, step275318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187087 : Forces 13 101 12 [1,7,0,10,3,0,9,11,5,0,2,4] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step187088 : Forces 13 101 12 [1,7,0,10,3,0,9,0,5,11,2,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step117306 : Forces 13 101 11 [1,7,0,10,3,0,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187085⟩, True.intro⟩, True.intro⟩, step187086⟩, True.intro⟩, step187087⟩, True.intro⟩, step187088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187089 : Forces 13 101 12 [1,7,0,0,3,10,9,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187090 : Forces 13 101 12 [1,7,11,0,3,10,9,0,5,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step275319 : Forces 13 101 13 [1,7,0,11,3,10,9,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step275320 : Forces 13 101 13 [1,7,12,11,3,10,9,0,5,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step275321 : Forces 13 101 13 [1,7,0,11,3,10,9,12,5,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step275322 : Forces 13 101 13 [1,7,0,11,3,10,9,0,5,12,2,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step187091 : Forces 13 101 12 [1,7,0,11,3,10,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275321⟩, True.intro⟩, step275322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187092 : Forces 13 101 12 [1,7,0,0,3,10,9,11,5,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step187093 : Forces 13 101 12 [1,7,0,0,3,10,9,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117307 : Forces 13 101 11 [1,7,0,0,3,10,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187090⟩, step187091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187092⟩, True.intro⟩, step187093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117308 : Forces 13 101 11 [1,7,0,0,3,0,9,10,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117309 : Forces 13 101 11 [1,7,0,0,3,0,9,0,5,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63518 : Forces 13 101 10 [1,7,0,0,3,0,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117305⟩, step117306⟩, True.intro⟩, step117307⟩, True.intro⟩, step117308⟩, True.intro⟩, step117309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63519 : Forces 13 101 10 [1,7,0,0,3,0,0,9,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step63520 : Forces 13 101 10 [1,7,0,0,3,0,0,0,5,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29863 : Forces 13 101 9 [1,7,0,0,3,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63515⟩, step63516⟩, True.intro⟩, step63517⟩, step63518⟩, step63519⟩, True.intro⟩, step63520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13730 : Forces 13 101 8 [1,7,0,0,3,0,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29863
  decide +kernel

theorem step29864 : Forces 13 101 9 [1,0,7,0,3,0,0,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step117310 : Forces 13 101 11 [1,8,7,0,3,0,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step117311 : Forces 13 101 11 [1,8,7,10,3,0,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step187094 : Forces 13 101 12 [1,8,7,0,3,10,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187095 : Forces 13 101 12 [1,8,7,11,3,10,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275323 : Forces 13 101 13 [1,8,7,0,3,10,11,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275324 : Forces 13 101 13 [1,8,7,12,3,10,11,0,5,0,2,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step409985 : Forces 13 101 15 [1,8,7,0,3,10,11,12,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step409986 : Forces 13 101 15 [1,8,7,14,3,10,11,12,5,0,2,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step409987 : Forces 13 101 15 [1,8,7,0,3,10,11,12,5,14,2,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step361140 : Forces 13 101 14 [1,8,7,0,3,10,11,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step409985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275325 : Forces 13 101 13 [1,8,7,0,3,10,11,12,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step361140
  decide +kernel

theorem step275326 : Forces 13 101 13 [1,8,7,0,3,10,11,0,5,12,2,4] [] Required := by
  refine priced 10002 [(556,p 0x54841c68c41842082102),(2222,p 0x4c841c2908),(555,p 0x94202908)] ?_
  decide +kernel

theorem step187096 : Forces 13 101 12 [1,8,7,0,3,10,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275325⟩, True.intro⟩, step275326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187097 : Forces 13 101 12 [1,8,7,0,3,10,0,11,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187098 : Forces 13 101 12 [1,8,7,0,3,10,0,0,5,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117312 : Forces 13 101 11 [1,8,7,0,3,10,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187095⟩, True.intro⟩, True.intro⟩, step187096⟩, step187097⟩, True.intro⟩, step187098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187099 : Forces 13 101 12 [1,8,7,0,3,0,10,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187100 : Forces 13 101 12 [1,8,7,11,3,0,10,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275327 : Forces 13 101 13 [1,8,7,0,3,11,10,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275328 : Forces 13 101 13 [1,8,7,12,3,11,10,0,5,0,2,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step361141 : Forces 13 101 14 [1,8,7,0,3,11,10,12,5,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361142 : Forces 13 101 14 [1,8,7,13,3,11,10,12,5,0,2,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step361143 : Forces 13 101 14 [1,8,7,0,3,11,10,12,5,13,2,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step275329 : Forces 13 101 13 [1,8,7,0,3,11,10,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step361141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275330 : Forces 13 101 13 [1,8,7,0,3,11,10,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187101 : Forces 13 101 12 [1,8,7,0,3,11,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275329⟩, True.intro⟩, step275330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187102 : Forces 13 101 12 [1,8,7,0,3,0,10,11,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step187103 : Forces 13 101 12 [1,8,7,0,3,0,10,0,5,11,2,4] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step117313 : Forces 13 101 11 [1,8,7,0,3,0,10,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187100⟩, True.intro⟩, step187101⟩, True.intro⟩, step187102⟩, True.intro⟩, step187103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117314 : Forces 13 101 11 [1,8,7,0,3,0,0,10,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step117315 : Forces 13 101 11 [1,8,7,0,3,0,0,0,5,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63521 : Forces 13 101 10 [1,8,7,0,3,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117311⟩, True.intro⟩, step117312⟩, step117313⟩, step117314⟩, True.intro⟩, step117315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29865 : Forces 13 101 9 [1,8,7,0,3,0,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63521
  decide +kernel

theorem step29866 : Forces 13 101 9 [1,0,7,8,3,0,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step29867 : Forces 13 101 9 [1,0,7,0,3,8,0,0,5,0,2,4] [] Required := by
  refine priced 9999 [(769,p 0x32629265324e612728f1883162882),(513,p 0x3262924d11ce60e728b10830e1882),(256,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step63522 : Forces 13 101 10 [1,0,7,0,3,0,8,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187104 : Forces 13 101 12 [1,9,7,0,3,0,8,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187105 : Forces 13 101 12 [1,9,7,11,3,0,8,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275331 : Forces 13 101 13 [1,9,7,0,3,11,8,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275332 : Forces 13 101 13 [1,9,7,12,3,11,8,0,5,0,2,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step275333 : Forces 13 101 13 [1,9,7,0,3,11,8,12,5,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275334 : Forces 13 101 13 [1,9,7,0,3,11,8,0,5,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187106 : Forces 13 101 12 [1,9,7,0,3,11,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step275331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275333⟩, True.intro⟩, step275334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187107 : Forces 13 101 12 [1,9,7,0,3,0,8,11,5,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187108 : Forces 13 101 12 [1,9,7,0,3,0,8,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117316 : Forces 13 101 11 [1,9,7,0,3,0,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187105⟩, True.intro⟩, step187106⟩, True.intro⟩, step187107⟩, True.intro⟩, step187108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63523 : Forces 13 101 10 [1,9,7,0,3,0,8,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117316
  decide +kernel

theorem step63524 : Forces 13 101 10 [1,0,7,9,3,0,8,0,5,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63525 : Forces 13 101 10 [1,0,7,0,3,9,8,0,5,0,2,4] [] Required := by
  refine priced 51 [(1,p 0x193149325a0e250612828f1c831a3082),(2,p 0x193149325a0e250612828f1883162882),(3,p 0x64c524992838d14830e1882)] ?_
  decide +kernel

theorem step63526 : Forces 13 101 10 [1,0,7,0,3,0,8,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63527 : Forces 13 101 10 [1,0,7,0,3,0,8,0,5,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29868 : Forces 13 101 9 [1,0,7,0,3,0,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63523⟩, True.intro⟩, step63524⟩, True.intro⟩, step63525⟩, True.intro⟩, step63526⟩, True.intro⟩, step63527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29869 : Forces 13 101 9 [1,0,7,0,3,0,0,8,5,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29870 : Forces 13 101 9 [1,0,7,0,3,0,0,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13731 : Forces 13 101 8 [1,0,7,0,3,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29865⟩, True.intro⟩, step29866⟩, True.intro⟩, step29867⟩, step29868⟩, step29869⟩, True.intro⟩, step29870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13732 : Forces 13 101 8 [1,0,0,7,3,0,0,0,5,0,2,4] [] Required := by
  refine priced 10000 [(75,p 0x64c524ca699062873106962882),(821,p 0x64c524ca699062873105962882),(74,p 0x64c524ba688e62873105962882),(37,p 0x64c5249a678e62873105922082),(187,p 0x64c52499e78e628631058e1882),(93,p 0x3cd18c50a1082),(541,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step13733 : Forces 13 101 8 [1,0,0,0,3,7,0,0,5,0,2,4] [] Required := by
  refine priced 9999 [(769,p 0x64c524ca649cc24e51e6962882),(257,p 0x64c5249a239cc1ce51a48e1882),(256,p 0x64c5249a239cc1ce51638e1882),(256,p 0x739c38a1082),(257,p 0x38a1082)] ?_
  decide +kernel

end Pure13L101
