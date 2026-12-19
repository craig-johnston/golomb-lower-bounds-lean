import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6225 : Forces 13 101 7 [1,0,0,0,5,0,0,0,2,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step6226 : Forces 13 101 7 [1,6,0,0,5,0,0,0,2,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28882 : Forces 13 101 9 [1,0,6,0,5,0,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step114350 : Forces 13 101 11 [1,8,6,0,5,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114351 : Forces 13 101 11 [1,8,6,10,5,0,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step114352 : Forces 13 101 11 [1,8,6,0,5,10,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step182549 : Forces 13 101 12 [1,8,6,0,5,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182550 : Forces 13 101 12 [1,8,6,11,5,0,10,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270331 : Forces 13 101 13 [1,8,6,0,5,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270332 : Forces 13 101 13 [1,8,6,12,5,11,10,0,2,0,4,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step270333 : Forces 13 101 13 [1,8,6,0,5,11,10,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270334 : Forces 13 101 13 [1,8,6,0,5,11,10,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step182551 : Forces 13 101 12 [1,8,6,0,5,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270333⟩, True.intro⟩, step270334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182552 : Forces 13 101 12 [1,8,6,0,5,0,10,11,2,0,4,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step182553 : Forces 13 101 12 [1,8,6,0,5,0,10,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114353 : Forces 13 101 11 [1,8,6,0,5,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182550⟩, True.intro⟩, step182551⟩, True.intro⟩, step182552⟩, True.intro⟩, step182553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114354 : Forces 13 101 11 [1,8,6,0,5,0,0,10,2,0,4,3] [] Required := by
  refine priced 9996 [(345,p 0x19314918a4174c931468c41852082902),(345,p 0x19314918a4134c931468c41852082902),(344,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step114355 : Forces 13 101 11 [1,8,6,0,5,0,0,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61538 : Forces 13 101 10 [1,8,6,0,5,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114351⟩, True.intro⟩, step114352⟩, step114353⟩, step114354⟩, True.intro⟩, step114355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28883 : Forces 13 101 9 [1,8,6,0,5,0,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61538
  decide +kernel

theorem step28884 : Forces 13 101 9 [1,0,6,8,5,0,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step61539 : Forces 13 101 10 [1,0,6,0,5,8,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step182554 : Forces 13 101 12 [1,9,6,0,5,8,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182555 : Forces 13 101 12 [1,9,6,11,5,8,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step270335 : Forces 13 101 13 [1,9,6,0,5,8,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270336 : Forces 13 101 13 [1,9,6,12,5,8,11,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step270337 : Forces 13 101 13 [1,9,6,0,5,8,11,12,2,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step270338 : Forces 13 101 13 [1,9,6,0,5,8,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182556 : Forces 13 101 12 [1,9,6,0,5,8,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270337⟩, True.intro⟩, step270338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182557 : Forces 13 101 12 [1,9,6,0,5,8,0,11,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182558 : Forces 13 101 12 [1,9,6,0,5,8,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114356 : Forces 13 101 11 [1,9,6,0,5,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182555⟩, True.intro⟩, True.intro⟩, step182556⟩, step182557⟩, True.intro⟩, step182558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61540 : Forces 13 101 10 [1,9,6,0,5,8,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114356
  decide +kernel

theorem step61541 : Forces 13 101 10 [1,0,6,9,5,8,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step114357 : Forces 13 101 11 [1,0,6,0,5,8,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114358 : Forces 13 101 11 [1,10,6,0,5,8,9,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step114359 : Forces 13 101 11 [1,0,6,10,5,8,9,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114360 : Forces 13 101 11 [1,0,6,0,5,8,9,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114361 : Forces 13 101 11 [1,0,6,0,5,8,9,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step61542 : Forces 13 101 10 [1,0,6,0,5,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114358⟩, True.intro⟩, step114359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114360⟩, True.intro⟩, step114361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61543 : Forces 13 101 10 [1,0,6,0,5,8,0,9,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61544 : Forces 13 101 10 [1,0,6,0,5,8,0,0,2,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28885 : Forces 13 101 9 [1,0,6,0,5,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61540⟩, True.intro⟩, step61541⟩, True.intro⟩, True.intro⟩, step61542⟩, step61543⟩, True.intro⟩, step61544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61545 : Forces 13 101 10 [1,0,6,0,5,0,8,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182559 : Forces 13 101 12 [1,9,6,0,5,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182560 : Forces 13 101 12 [1,9,6,11,5,0,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step182561 : Forces 13 101 12 [1,9,6,0,5,11,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step182562 : Forces 13 101 12 [1,9,6,0,5,0,8,11,2,0,4,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step182563 : Forces 13 101 12 [1,9,6,0,5,0,8,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114362 : Forces 13 101 11 [1,9,6,0,5,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182560⟩, True.intro⟩, step182561⟩, True.intro⟩, step182562⟩, True.intro⟩, step182563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61546 : Forces 13 101 10 [1,9,6,0,5,0,8,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114362
  decide +kernel

theorem step61547 : Forces 13 101 10 [1,0,6,9,5,0,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61548 : Forces 13 101 10 [1,0,6,0,5,9,8,0,2,0,4,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61549 : Forces 13 101 10 [1,0,6,0,5,0,8,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61550 : Forces 13 101 10 [1,0,6,0,5,0,8,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28886 : Forces 13 101 9 [1,0,6,0,5,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61546⟩, True.intro⟩, step61547⟩, True.intro⟩, step61548⟩, True.intro⟩, step61549⟩, True.intro⟩, step61550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28887 : Forces 13 101 9 [1,0,6,0,5,0,0,8,2,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x326292314832a9262911883162882),(2,p 0x326292314832a92628d1883162882),(2,p 0x32629231482e992628d1883162882),(10,p 0x326292314826990628d1883162882),(3,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step28888 : Forces 13 101 9 [1,0,6,0,5,0,0,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13274 : Forces 13 101 8 [1,0,6,0,5,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28883⟩, True.intro⟩, step28884⟩, True.intro⟩, step28885⟩, step28886⟩, step28887⟩, True.intro⟩, step28888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6227 : Forces 13 101 7 [1,0,6,0,5,0,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13274
  decide +kernel

theorem step6228 : Forces 13 101 7 [1,0,0,6,5,0,0,0,2,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step28889 : Forces 13 101 9 [1,0,0,0,5,6,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step114363 : Forces 13 101 11 [1,8,0,0,5,6,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step270339 : Forces 13 101 13 [1,8,10,0,5,6,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270340 : Forces 13 101 13 [1,8,10,12,5,6,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step270341 : Forces 13 101 13 [1,8,10,0,5,6,12,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step270342 : Forces 13 101 13 [1,8,10,0,5,6,0,12,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step270343 : Forces 13 101 13 [1,8,10,0,5,6,0,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step182564 : Forces 13 101 12 [1,8,10,0,5,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270340⟩, True.intro⟩, True.intro⟩, step270341⟩, step270342⟩, True.intro⟩, step270343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114364 : Forces 13 101 11 [1,8,10,0,5,6,0,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182564
  decide +kernel

theorem step114365 : Forces 13 101 11 [1,8,0,10,5,6,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x19314932c92730939439c834618830c2),(123,p 0x19314932992730939439c834618830c2),(247,p 0x19314932992730939439c834518828c2),(618,p 0xc98a4934c739839ca2c318818c2)] ?_
  decide +kernel

theorem step270344 : Forces 13 101 13 [1,8,0,0,5,6,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270345 : Forces 13 101 13 [1,8,12,0,5,6,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step270346 : Forces 13 101 13 [1,8,0,12,5,6,10,0,2,0,4,3] [] Required := by
  refine priced 10002 [(370,p 0x64c524c9683894184a0a3c618830c2),(371,p 0x64c524c9483894184a0a34518828c2),(370,p 0x64c5244a1024318818c2)] ?_
  decide +kernel

theorem step270347 : Forces 13 101 13 [1,8,0,0,5,6,10,12,2,0,4,3] [] Required := by
  refine priced 9999 [(278,p 0xc98a48c520628e314618a2933c618830c2),(555,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step270348 : Forces 13 101 13 [1,8,0,0,5,6,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step182565 : Forces 13 101 12 [1,8,0,0,5,6,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270345⟩, step270346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270347⟩, True.intro⟩, step270348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114366 : Forces 13 101 11 [1,8,0,0,5,6,10,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182565
  decide +kernel

theorem step114367 : Forces 13 101 11 [1,8,0,0,5,6,0,10,2,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f34518828c2),(527,p 0x19314918a41324e610728d34418820c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step114368 : Forces 13 101 11 [1,8,0,0,5,6,0,0,2,10,4,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61551 : Forces 13 101 10 [1,8,0,0,5,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114364⟩, step114365⟩, True.intro⟩, True.intro⟩, step114366⟩, step114367⟩, True.intro⟩, step114368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28890 : Forces 13 101 9 [1,8,0,0,5,6,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61551
  decide +kernel

theorem step61552 : Forces 13 101 10 [1,0,8,0,5,6,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step270349 : Forces 13 101 13 [1,9,8,0,5,6,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270350 : Forces 13 101 13 [1,9,8,12,5,6,0,0,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step270351 : Forces 13 101 13 [1,9,8,0,5,6,12,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step270352 : Forces 13 101 13 [1,9,8,0,5,6,0,12,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step270353 : Forces 13 101 13 [1,9,8,0,5,6,0,0,2,12,4,3] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step182566 : Forces 13 101 12 [1,9,8,0,5,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270350⟩, True.intro⟩, True.intro⟩, step270351⟩, step270352⟩, True.intro⟩, step270353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114369 : Forces 13 101 11 [1,9,8,0,5,6,0,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182566
  decide +kernel

theorem step61553 : Forces 13 101 10 [1,9,8,0,5,6,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114369
  decide +kernel

theorem step61554 : Forces 13 101 10 [1,0,8,9,5,6,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step61555 : Forces 13 101 10 [1,0,8,0,5,6,9,0,2,0,4,3] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x64c524992838b10830e1882)] ?_
  decide +kernel

theorem step61556 : Forces 13 101 10 [1,0,8,0,5,6,0,9,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step61557 : Forces 13 101 10 [1,0,8,0,5,6,0,0,2,9,4,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step28891 : Forces 13 101 9 [1,0,8,0,5,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61553⟩, True.intro⟩, step61554⟩, True.intro⟩, True.intro⟩, step61555⟩, step61556⟩, True.intro⟩, step61557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28892 : Forces 13 101 9 [1,0,0,8,5,6,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step28893 : Forces 13 101 9 [1,0,0,0,5,6,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c4a0c25051e79a3082),(417,p 0x32629264a41c4a0c25051e6962882),(625,p 0xc98a49325071a48e1882),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step28894 : Forces 13 101 9 [1,0,0,0,5,6,0,8,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc24e51a6922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step28895 : Forces 13 101 9 [1,0,0,0,5,6,0,0,2,8,4,3] [] Required := by
  refine priced 10002 [(75,p 0xcaa49cc20e51e6962882),(298,p 0xcaa49cc20e51e5962882),(75,p 0xca649cc20e51e5962882),(74,p 0xca641cc20e51e5962882),(299,p 0xca641cc20e51a5962882),(75,p 0xaa241cc20e51a5961882),(149,p 0x9a239cc1ce51a38e1882),(373,p 0x8a239cc1ce51638e1882),(149,p 0x44f1ce61638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step13275 : Forces 13 101 8 [1,0,0,0,5,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28890⟩, step28891⟩, step28892⟩, True.intro⟩, True.intro⟩, step28893⟩, step28894⟩, True.intro⟩, step28895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6229 : Forces 13 101 7 [1,0,0,0,5,6,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13275
  decide +kernel

theorem step28896 : Forces 13 101 9 [1,0,0,0,5,0,6,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step114370 : Forces 13 101 11 [1,8,0,0,5,0,6,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182567 : Forces 13 101 12 [1,8,10,0,5,0,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182568 : Forces 13 101 12 [1,8,10,11,5,0,6,0,2,0,4,3] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step270354 : Forces 13 101 13 [1,8,10,0,5,11,6,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270355 : Forces 13 101 13 [1,8,10,12,5,11,6,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step270356 : Forces 13 101 13 [1,8,10,0,5,11,6,12,2,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step270357 : Forces 13 101 13 [1,8,10,0,5,11,6,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step182569 : Forces 13 101 12 [1,8,10,0,5,11,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270356⟩, True.intro⟩, step270357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182570 : Forces 13 101 12 [1,8,10,0,5,0,6,11,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step182571 : Forces 13 101 12 [1,8,10,0,5,0,6,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step114371 : Forces 13 101 11 [1,8,10,0,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182568⟩, True.intro⟩, step182569⟩, True.intro⟩, step182570⟩, True.intro⟩, step182571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182572 : Forces 13 101 12 [1,8,0,10,5,0,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182573 : Forces 13 101 12 [1,8,11,10,5,0,6,0,2,0,4,3] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step182574 : Forces 13 101 12 [1,8,0,10,5,11,6,0,2,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x64c524c9483894184a0a34518828c2),(417,p 0x193149264a0e2c418820c2),(208,p 0x193149264a0e24318818c2)] ?_
  decide +kernel

theorem step182575 : Forces 13 101 12 [1,8,0,10,5,0,6,11,2,0,4,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step182576 : Forces 13 101 12 [1,8,0,10,5,0,6,0,2,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step114372 : Forces 13 101 11 [1,8,0,10,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182573⟩, True.intro⟩, True.intro⟩, step182574⟩, True.intro⟩, step182575⟩, True.intro⟩, step182576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182577 : Forces 13 101 12 [1,8,0,0,5,10,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270358 : Forces 13 101 13 [1,8,11,0,5,10,6,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270359 : Forces 13 101 13 [1,8,11,12,5,10,6,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step270360 : Forces 13 101 13 [1,8,11,0,5,10,6,12,2,0,4,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step270361 : Forces 13 101 13 [1,8,11,0,5,10,6,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step182578 : Forces 13 101 12 [1,8,11,0,5,10,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270360⟩, True.intro⟩, step270361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182579 : Forces 13 101 12 [1,8,0,11,5,10,6,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step182580 : Forces 13 101 12 [1,8,0,0,5,10,6,11,2,0,4,3] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step182581 : Forces 13 101 12 [1,8,0,0,5,10,6,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step114373 : Forces 13 101 11 [1,8,0,0,5,10,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182578⟩, step182579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182580⟩, True.intro⟩, step182581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114374 : Forces 13 101 11 [1,8,0,0,5,0,6,10,2,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628d2c518828c2),(2,p 0x18c61218c6)] ?_
  decide +kernel

theorem step114375 : Forces 13 101 11 [1,8,0,0,5,0,6,0,2,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61558 : Forces 13 101 10 [1,8,0,0,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114371⟩, step114372⟩, True.intro⟩, step114373⟩, True.intro⟩, step114374⟩, True.intro⟩, step114375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28897 : Forces 13 101 9 [1,8,0,0,5,0,6,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61558
  decide +kernel

theorem step61559 : Forces 13 101 10 [1,0,8,0,5,0,6,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182582 : Forces 13 101 12 [1,9,8,0,5,0,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182583 : Forces 13 101 12 [1,9,8,11,5,0,6,0,2,0,4,3] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step182584 : Forces 13 101 12 [1,9,8,0,5,11,6,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182585 : Forces 13 101 12 [1,9,8,0,5,0,6,11,2,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step182586 : Forces 13 101 12 [1,9,8,0,5,0,6,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step114376 : Forces 13 101 11 [1,9,8,0,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182583⟩, True.intro⟩, step182584⟩, True.intro⟩, step182585⟩, True.intro⟩, step182586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61560 : Forces 13 101 10 [1,9,8,0,5,0,6,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114376
  decide +kernel

theorem step61561 : Forces 13 101 10 [1,0,8,9,5,0,6,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61562 : Forces 13 101 10 [1,0,8,0,5,9,6,0,2,0,4,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61563 : Forces 13 101 10 [1,0,8,0,5,0,6,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61564 : Forces 13 101 10 [1,0,8,0,5,0,6,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28898 : Forces 13 101 9 [1,0,8,0,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61560⟩, True.intro⟩, step61561⟩, True.intro⟩, step61562⟩, True.intro⟩, step61563⟩, True.intro⟩, step61564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28899 : Forces 13 101 9 [1,0,0,8,5,0,6,0,2,0,4,3] [] Required := by
  refine priced 10001 [(155,p 0x32629264c41ca9262873107962882),(260,p 0x32629264b41c99262873107962882),(155,p 0x32629264b41c99262873106962882),(259,p 0x3262924c941c78e62873105962882),(52,p 0x3262924c941c78e628731058e1882),(259,p 0x3262924c941c78e628631058e1882)] ?_
  decide +kernel

theorem step28900 : Forces 13 101 9 [1,0,0,0,5,8,6,0,2,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c4a0c25051e79a3082),(417,p 0x32629264a41c4a0c25051e6962882),(625,p 0xc98a49325071a48e1882),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step28901 : Forces 13 101 9 [1,0,0,0,5,0,6,8,2,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step28902 : Forces 13 101 9 [1,0,0,0,5,0,6,0,2,8,4,3] [] Required := by
  refine priced 10001 [(370,p 0xc96839320c51e7962882),(93,p 0xc9483931cc51e7962882),(93,p 0x990838f1cc51e58e1882),(1388,p 0x990838f18c51638e1882),(93,p 0x12840f18c51638e1882)] ?_
  decide +kernel

theorem step13276 : Forces 13 101 8 [1,0,0,0,5,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28897⟩, step28898⟩, step28899⟩, True.intro⟩, step28900⟩, True.intro⟩, step28901⟩, True.intro⟩, step28902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6230 : Forces 13 101 7 [1,0,0,0,5,0,6,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13276
  decide +kernel

theorem step6231 : Forces 13 101 7 [1,0,0,0,5,0,0,6,2,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6232 : Forces 13 101 7 [1,0,0,0,5,0,0,0,2,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2397 : Forces 13 101 6 [1,0,0,0,5,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step6225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6226⟩, step6227⟩, step6228⟩, True.intro⟩, step6229⟩, step6230⟩, step6231⟩, True.intro⟩, step6232⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
