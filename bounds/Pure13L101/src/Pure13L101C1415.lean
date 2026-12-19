import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39964 : Forces 13 101 9 [1,4,0,0,6,0,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step144121 : Forces 13 101 11 [1,4,8,0,6,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144122 : Forces 13 101 11 [1,4,8,10,6,0,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step222198 : Forces 13 101 12 [1,4,8,0,6,10,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222199 : Forces 13 101 12 [1,4,8,11,6,10,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step422899 : Forces 13 101 15 [1,4,8,0,6,10,11,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422900 : Forces 13 101 15 [1,4,8,14,6,10,11,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step440532 : Forces 13 101 16 [1,4,8,0,6,10,11,14,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440533 : Forces 13 101 16 [1,4,8,15,6,10,11,14,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step440534 : Forces 13 101 16 [1,4,8,0,6,10,11,14,3,15,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step422901 : Forces 13 101 15 [1,4,8,0,6,10,11,14,3,0,7,2] [] Required := by
  refine splitGap ?_ step440532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422902 : Forces 13 101 15 [1,4,8,0,6,10,11,0,3,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step385568 : Forces 13 101 14 [1,4,8,0,6,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422901⟩, True.intro⟩, step422902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315468 : Forces 13 101 13 [1,4,8,0,6,10,11,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385568
  decide +kernel

theorem step222200 : Forces 13 101 12 [1,4,8,0,6,10,11,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315468
  decide +kernel

theorem step222201 : Forces 13 101 12 [1,4,8,0,6,10,0,11,3,0,7,2] [] Required := by
  refine priced 2 [(1,p 0xa94a48739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step222202 : Forces 13 101 12 [1,4,8,0,6,10,0,0,3,11,7,2] [] Required := by
  refine priced 9999 [(476,p 0x1544739868a41852082902),(2381,p 0x134473982908),(476,p 0x133c73982908)] ?_
  decide +kernel

theorem step144123 : Forces 13 101 11 [1,4,8,0,6,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222199⟩, True.intro⟩, True.intro⟩, step222200⟩, step222201⟩, True.intro⟩, step222202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222203 : Forces 13 101 12 [1,4,8,0,6,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222204 : Forces 13 101 12 [1,4,8,11,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 10001 [(435,p 0x64c524c94839324c50e620630c3184),(435,p 0x1931492a4a0e4c73143188),(434,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step422903 : Forces 13 101 15 [1,4,8,0,6,11,10,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422904 : Forces 13 101 15 [1,4,8,14,6,11,10,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step422905 : Forces 13 101 15 [1,4,8,0,6,11,10,14,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step422906 : Forces 13 101 15 [1,4,8,0,6,11,10,0,3,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step385569 : Forces 13 101 14 [1,4,8,0,6,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422905⟩, True.intro⟩, step422906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315469 : Forces 13 101 13 [1,4,8,0,6,11,10,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385569
  decide +kernel

theorem step222205 : Forces 13 101 12 [1,4,8,0,6,11,10,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315469
  decide +kernel

theorem step440535 : Forces 13 101 16 [1,4,8,0,6,0,10,11,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440536 : Forces 13 101 16 [1,4,8,15,6,0,10,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step440537 : Forces 13 101 16 [1,4,8,0,6,15,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step440538 : Forces 13 101 16 [1,4,8,0,6,0,10,11,3,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step422907 : Forces 13 101 15 [1,4,8,0,6,0,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step440535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440536⟩, True.intro⟩, step440537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385570 : Forces 13 101 14 [1,4,8,0,6,0,10,11,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step422907
  decide +kernel

theorem step315470 : Forces 13 101 13 [1,4,8,0,6,0,10,11,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385570
  decide +kernel

theorem step222206 : Forces 13 101 12 [1,4,8,0,6,0,10,11,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315470
  decide +kernel

theorem step222207 : Forces 13 101 12 [1,4,8,0,6,0,10,0,3,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144124 : Forces 13 101 11 [1,4,8,0,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222204⟩, True.intro⟩, step222205⟩, True.intro⟩, step222206⟩, True.intro⟩, step222207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144125 : Forces 13 101 11 [1,4,8,0,6,0,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144126 : Forces 13 101 11 [1,4,8,0,6,0,0,0,3,10,7,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83272 : Forces 13 101 10 [1,4,8,0,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144122⟩, True.intro⟩, step144123⟩, step144124⟩, step144125⟩, True.intro⟩, step144126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39965 : Forces 13 101 9 [1,4,8,0,6,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83272
  decide +kernel

theorem step144127 : Forces 13 101 11 [1,4,0,8,6,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step144128 : Forces 13 101 11 [1,4,10,8,6,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step222208 : Forces 13 101 12 [1,4,0,8,6,10,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222209 : Forces 13 101 12 [1,4,11,8,6,10,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315471 : Forces 13 101 13 [1,4,0,8,6,10,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315472 : Forces 13 101 13 [1,4,12,8,6,10,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315473 : Forces 13 101 13 [1,4,0,8,6,10,11,12,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315474 : Forces 13 101 13 [1,4,0,8,6,10,11,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step222210 : Forces 13 101 12 [1,4,0,8,6,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315473⟩, True.intro⟩, step315474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222211 : Forces 13 101 12 [1,4,0,8,6,10,0,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step222212 : Forces 13 101 12 [1,4,0,8,6,10,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144129 : Forces 13 101 11 [1,4,0,8,6,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222210⟩, step222211⟩, True.intro⟩, step222212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222213 : Forces 13 101 12 [1,4,0,8,6,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222214 : Forces 13 101 12 [1,4,11,8,6,0,10,0,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c73143988),(1,p 0x1931492a4a0e4c73143988)] ?_
  decide +kernel

theorem step315475 : Forces 13 101 13 [1,4,0,8,6,11,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315476 : Forces 13 101 13 [1,4,12,8,6,11,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315477 : Forces 13 101 13 [1,4,0,8,6,11,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315478 : Forces 13 101 13 [1,4,0,8,6,11,10,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step222215 : Forces 13 101 12 [1,4,0,8,6,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315477⟩, True.intro⟩, step315478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222216 : Forces 13 101 12 [1,4,0,8,6,0,10,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step222217 : Forces 13 101 12 [1,4,0,8,6,0,10,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144130 : Forces 13 101 11 [1,4,0,8,6,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222214⟩, True.intro⟩, True.intro⟩, step222215⟩, True.intro⟩, step222216⟩, True.intro⟩, step222217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222218 : Forces 13 101 12 [1,4,0,8,6,0,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step222219 : Forces 13 101 12 [1,4,11,8,6,0,0,10,3,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step315479 : Forces 13 101 13 [1,4,0,8,6,11,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315480 : Forces 13 101 13 [1,4,12,8,6,11,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315481 : Forces 13 101 13 [1,4,0,8,6,11,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315482 : Forces 13 101 13 [1,4,0,8,6,11,0,10,3,12,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step222220 : Forces 13 101 12 [1,4,0,8,6,11,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315481⟩, True.intro⟩, True.intro⟩, step315482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315483 : Forces 13 101 13 [1,4,0,8,6,0,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315484 : Forces 13 101 13 [1,4,12,8,6,0,11,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step315485 : Forces 13 101 13 [1,4,0,8,6,12,11,10,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315486 : Forces 13 101 13 [1,4,0,8,6,0,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222221 : Forces 13 101 12 [1,4,0,8,6,0,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315484⟩, True.intro⟩, True.intro⟩, step315485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222222 : Forces 13 101 12 [1,4,0,8,6,0,0,10,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144131 : Forces 13 101 11 [1,4,0,8,6,0,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222219⟩, True.intro⟩, True.intro⟩, step222220⟩, step222221⟩, True.intro⟩, True.intro⟩, step222222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222223 : Forces 13 101 12 [1,4,0,8,6,0,0,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step222224 : Forces 13 101 12 [1,4,11,8,6,0,0,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step222225 : Forces 13 101 12 [1,4,0,8,6,11,0,0,3,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step315487 : Forces 13 101 13 [1,4,0,8,6,0,11,0,3,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315488 : Forces 13 101 13 [1,4,12,8,6,0,11,0,3,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step440539 : Forces 13 101 16 [1,4,0,8,6,12,11,0,3,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step440540 : Forces 13 101 16 [1,4,15,8,6,12,11,0,3,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step440541 : Forces 13 101 16 [1,4,0,8,6,12,11,15,3,10,7,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step422908 : Forces 13 101 15 [1,4,0,8,6,12,11,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step440539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385571 : Forces 13 101 14 [1,4,0,8,6,12,11,0,3,10,7,2] [] Required := by
  refine advance 3 5 ?_ step422908
  decide +kernel

theorem step315489 : Forces 13 101 13 [1,4,0,8,6,12,11,0,3,10,7,2] [] Required := by
  refine advance 8 10 ?_ step385571
  decide +kernel

theorem step315490 : Forces 13 101 13 [1,4,0,8,6,0,11,12,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step222226 : Forces 13 101 12 [1,4,0,8,6,0,11,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step315487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315488⟩, True.intro⟩, True.intro⟩, step315489⟩, True.intro⟩, step315490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222227 : Forces 13 101 12 [1,4,0,8,6,0,0,11,3,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step144132 : Forces 13 101 11 [1,4,0,8,6,0,0,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222224⟩, True.intro⟩, True.intro⟩, step222225⟩, step222226⟩, step222227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83273 : Forces 13 101 10 [1,4,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144128⟩, True.intro⟩, True.intro⟩, step144129⟩, step144130⟩, step144131⟩, True.intro⟩, step144132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39966 : Forces 13 101 9 [1,4,0,8,6,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83273
  decide +kernel

theorem step144133 : Forces 13 101 11 [1,4,0,0,6,8,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step144134 : Forces 13 101 11 [1,4,10,0,6,8,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step222228 : Forces 13 101 12 [1,4,0,10,6,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222229 : Forces 13 101 12 [1,4,11,10,6,8,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315491 : Forces 13 101 13 [1,4,0,10,6,8,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315492 : Forces 13 101 13 [1,4,12,10,6,8,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315493 : Forces 13 101 13 [1,4,0,10,6,8,11,12,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315494 : Forces 13 101 13 [1,4,0,10,6,8,11,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step222230 : Forces 13 101 12 [1,4,0,10,6,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315493⟩, True.intro⟩, step315494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222231 : Forces 13 101 12 [1,4,0,10,6,8,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222232 : Forces 13 101 12 [1,4,0,10,6,8,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144135 : Forces 13 101 11 [1,4,0,10,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222230⟩, step222231⟩, True.intro⟩, step222232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222233 : Forces 13 101 12 [1,4,0,0,6,8,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step315495 : Forces 13 101 13 [1,4,11,0,6,8,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step315496 : Forces 13 101 13 [1,4,11,12,6,8,10,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315497 : Forces 13 101 13 [1,4,11,0,6,8,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315498 : Forces 13 101 13 [1,4,11,0,6,8,10,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step222234 : Forces 13 101 12 [1,4,11,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315497⟩, True.intro⟩, step315498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315499 : Forces 13 101 13 [1,4,0,11,6,8,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315500 : Forces 13 101 13 [1,4,12,11,6,8,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315501 : Forces 13 101 13 [1,4,0,11,6,8,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315502 : Forces 13 101 13 [1,4,0,11,6,8,10,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step222235 : Forces 13 101 12 [1,4,0,11,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315501⟩, True.intro⟩, step315502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222236 : Forces 13 101 12 [1,4,0,0,6,8,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222237 : Forces 13 101 12 [1,4,0,0,6,8,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144136 : Forces 13 101 11 [1,4,0,0,6,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222234⟩, step222235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222236⟩, True.intro⟩, step222237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222238 : Forces 13 101 12 [1,4,0,0,6,8,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step315503 : Forces 13 101 13 [1,4,11,0,6,8,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step315504 : Forces 13 101 13 [1,4,11,12,6,8,0,10,3,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step450134 : Forces 13 101 18 [1,4,11,0,6,8,12,10,3,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450135 : Forces 13 101 18 [1,4,11,17,6,8,12,10,3,0,7,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step450136 : Forces 13 101 18 [1,4,11,0,6,8,12,10,3,17,7,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step447871 : Forces 13 101 17 [1,4,11,0,6,8,12,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step450134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440542 : Forces 13 101 16 [1,4,11,0,6,8,12,10,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step447871
  decide +kernel

theorem step422909 : Forces 13 101 15 [1,4,11,0,6,8,12,10,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step440542
  decide +kernel

theorem step385572 : Forces 13 101 14 [1,4,11,0,6,8,12,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step422909
  decide +kernel

theorem step315505 : Forces 13 101 13 [1,4,11,0,6,8,12,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385572
  decide +kernel

theorem step315506 : Forces 13 101 13 [1,4,11,0,6,8,0,10,3,12,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222239 : Forces 13 101 12 [1,4,11,0,6,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315504⟩, True.intro⟩, True.intro⟩, step315505⟩, True.intro⟩, True.intro⟩, step315506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315507 : Forces 13 101 13 [1,4,0,11,6,8,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315508 : Forces 13 101 13 [1,4,12,11,6,8,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315509 : Forces 13 101 13 [1,4,0,11,6,8,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315510 : Forces 13 101 13 [1,4,0,11,6,8,0,10,3,12,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step222240 : Forces 13 101 12 [1,4,0,11,6,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315509⟩, True.intro⟩, True.intro⟩, step315510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315511 : Forces 13 101 13 [1,4,0,0,6,8,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step440543 : Forces 13 101 16 [1,4,12,0,6,8,11,10,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440544 : Forces 13 101 16 [1,4,12,15,6,8,11,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step440545 : Forces 13 101 16 [1,4,12,0,6,8,11,10,3,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step422910 : Forces 13 101 15 [1,4,12,0,6,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step440543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385573 : Forces 13 101 14 [1,4,12,0,6,8,11,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step422910
  decide +kernel

theorem step315512 : Forces 13 101 13 [1,4,12,0,6,8,11,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385573
  decide +kernel

theorem step315513 : Forces 13 101 13 [1,4,0,12,6,8,11,10,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315514 : Forces 13 101 13 [1,4,0,0,6,8,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222241 : Forces 13 101 12 [1,4,0,0,6,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315512⟩, step315513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222242 : Forces 13 101 12 [1,4,0,0,6,8,0,10,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144137 : Forces 13 101 11 [1,4,0,0,6,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222239⟩, step222240⟩, True.intro⟩, True.intro⟩, step222241⟩, True.intro⟩, True.intro⟩, step222242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144138 : Forces 13 101 11 [1,4,0,0,6,8,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step83274 : Forces 13 101 10 [1,4,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144134⟩, step144135⟩, True.intro⟩, True.intro⟩, step144136⟩, step144137⟩, True.intro⟩, step144138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39967 : Forces 13 101 9 [1,4,0,0,6,8,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83274
  decide +kernel

theorem step144139 : Forces 13 101 11 [1,4,0,0,6,0,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222243 : Forces 13 101 12 [1,4,10,0,6,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222244 : Forces 13 101 12 [1,4,10,11,6,0,8,0,3,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step315515 : Forces 13 101 13 [1,4,10,0,6,11,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step315516 : Forces 13 101 13 [1,4,10,12,6,11,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315517 : Forces 13 101 13 [1,4,10,0,6,11,8,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315518 : Forces 13 101 13 [1,4,10,0,6,11,8,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step222245 : Forces 13 101 12 [1,4,10,0,6,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315517⟩, True.intro⟩, step315518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222246 : Forces 13 101 12 [1,4,10,0,6,0,8,11,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222247 : Forces 13 101 12 [1,4,10,0,6,0,8,0,3,11,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144140 : Forces 13 101 11 [1,4,10,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222244⟩, True.intro⟩, step222245⟩, True.intro⟩, step222246⟩, True.intro⟩, step222247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222248 : Forces 13 101 12 [1,4,0,10,6,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222249 : Forces 13 101 12 [1,4,11,10,6,0,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315519 : Forces 13 101 13 [1,4,0,10,6,11,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315520 : Forces 13 101 13 [1,4,12,10,6,11,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315521 : Forces 13 101 13 [1,4,0,10,6,11,8,12,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315522 : Forces 13 101 13 [1,4,0,10,6,11,8,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step222250 : Forces 13 101 12 [1,4,0,10,6,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315521⟩, True.intro⟩, step315522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315523 : Forces 13 101 13 [1,4,0,10,6,0,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315524 : Forces 13 101 13 [1,4,12,10,6,0,8,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step315525 : Forces 13 101 13 [1,4,0,10,6,12,8,11,3,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315526 : Forces 13 101 13 [1,4,0,10,6,0,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222251 : Forces 13 101 12 [1,4,0,10,6,0,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315524⟩, True.intro⟩, True.intro⟩, step315525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315527 : Forces 13 101 13 [1,4,0,10,6,0,8,0,3,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315528 : Forces 13 101 13 [1,4,12,10,6,0,8,0,3,11,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315529 : Forces 13 101 13 [1,4,0,10,6,12,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step315530 : Forces 13 101 13 [1,4,0,10,6,0,8,12,3,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222252 : Forces 13 101 12 [1,4,0,10,6,0,8,0,3,11,7,2] [] Required := by
  refine splitGap ?_ step315527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315528⟩, True.intro⟩, True.intro⟩, step315529⟩, True.intro⟩, step315530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144141 : Forces 13 101 11 [1,4,0,10,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222249⟩, True.intro⟩, True.intro⟩, step222250⟩, True.intro⟩, step222251⟩, True.intro⟩, step222252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222253 : Forces 13 101 12 [1,4,0,0,6,10,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222254 : Forces 13 101 12 [1,4,11,0,6,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315531 : Forces 13 101 13 [1,4,0,11,6,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315532 : Forces 13 101 13 [1,4,12,11,6,10,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315533 : Forces 13 101 13 [1,4,0,11,6,10,8,12,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315534 : Forces 13 101 13 [1,4,0,11,6,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step222255 : Forces 13 101 12 [1,4,0,11,6,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315533⟩, True.intro⟩, step315534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315535 : Forces 13 101 13 [1,4,0,0,6,10,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315536 : Forces 13 101 13 [1,4,12,0,6,10,8,11,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315537 : Forces 13 101 13 [1,4,0,12,6,10,8,11,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315538 : Forces 13 101 13 [1,4,0,0,6,10,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222256 : Forces 13 101 12 [1,4,0,0,6,10,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315536⟩, step315537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222257 : Forces 13 101 12 [1,4,0,0,6,10,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144142 : Forces 13 101 11 [1,4,0,0,6,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222254⟩, step222255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222256⟩, True.intro⟩, step222257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222258 : Forces 13 101 12 [1,4,0,0,6,0,8,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step315539 : Forces 13 101 13 [1,4,11,0,6,0,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step315540 : Forces 13 101 13 [1,4,11,12,6,0,8,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step315541 : Forces 13 101 13 [1,4,11,0,6,12,8,10,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315542 : Forces 13 101 13 [1,4,11,0,6,0,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222259 : Forces 13 101 12 [1,4,11,0,6,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315540⟩, True.intro⟩, step315541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315543 : Forces 13 101 13 [1,4,0,11,6,0,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315544 : Forces 13 101 13 [1,4,12,11,6,0,8,10,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315545 : Forces 13 101 13 [1,4,0,11,6,12,8,10,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315546 : Forces 13 101 13 [1,4,0,11,6,0,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222260 : Forces 13 101 12 [1,4,0,11,6,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315544⟩, True.intro⟩, True.intro⟩, step315545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315547 : Forces 13 101 13 [1,4,0,0,6,11,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315548 : Forces 13 101 13 [1,4,12,0,6,11,8,10,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315549 : Forces 13 101 13 [1,4,0,12,6,11,8,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step315550 : Forces 13 101 13 [1,4,0,0,6,11,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222261 : Forces 13 101 12 [1,4,0,0,6,11,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315548⟩, step315549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222262 : Forces 13 101 12 [1,4,0,0,6,0,8,10,3,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step144143 : Forces 13 101 11 [1,4,0,0,6,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222259⟩, step222260⟩, True.intro⟩, step222261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222263 : Forces 13 101 12 [1,4,0,0,6,0,8,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222264 : Forces 13 101 12 [1,4,11,0,6,0,8,0,3,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step222265 : Forces 13 101 12 [1,4,0,11,6,0,8,0,3,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step222266 : Forces 13 101 12 [1,4,0,0,6,11,8,0,3,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step222267 : Forces 13 101 12 [1,4,0,0,6,0,8,11,3,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144144 : Forces 13 101 11 [1,4,0,0,6,0,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222264⟩, step222265⟩, True.intro⟩, step222266⟩, True.intro⟩, step222267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83275 : Forces 13 101 10 [1,4,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144140⟩, step144141⟩, True.intro⟩, step144142⟩, True.intro⟩, step144143⟩, True.intro⟩, step144144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39968 : Forces 13 101 9 [1,4,0,0,6,0,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83275
  decide +kernel

theorem step144145 : Forces 13 101 11 [1,4,0,0,6,0,0,8,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step315551 : Forces 13 101 13 [1,4,10,0,6,0,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step315552 : Forces 13 101 13 [1,4,10,12,6,0,0,8,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step385574 : Forces 13 101 14 [1,4,10,0,6,12,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385575 : Forces 13 101 14 [1,4,10,13,6,12,0,8,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step447872 : Forces 13 101 17 [1,4,10,0,6,12,13,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447873 : Forces 13 101 17 [1,4,10,16,6,12,13,8,3,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step447874 : Forces 13 101 17 [1,4,10,0,6,12,13,8,3,16,7,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step440546 : Forces 13 101 16 [1,4,10,0,6,12,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422911 : Forces 13 101 15 [1,4,10,0,6,12,13,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440546
  decide +kernel

theorem step385576 : Forces 13 101 14 [1,4,10,0,6,12,13,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422911
  decide +kernel

theorem step385577 : Forces 13 101 14 [1,4,10,0,6,12,0,8,3,13,7,2] [] Required := by
  refine priced 9 [(1,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step315553 : Forces 13 101 13 [1,4,10,0,6,12,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385575⟩, True.intro⟩, True.intro⟩, step385576⟩, True.intro⟩, True.intro⟩, step385577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385578 : Forces 13 101 14 [1,4,10,0,6,0,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step385579 : Forces 13 101 14 [1,4,10,13,6,0,12,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step447875 : Forces 13 101 17 [1,4,10,0,6,13,12,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447876 : Forces 13 101 17 [1,4,10,16,6,13,12,8,3,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step447877 : Forces 13 101 17 [1,4,10,0,6,13,12,8,3,16,7,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step440547 : Forces 13 101 16 [1,4,10,0,6,13,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422912 : Forces 13 101 15 [1,4,10,0,6,13,12,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440547
  decide +kernel

theorem step385580 : Forces 13 101 14 [1,4,10,0,6,13,12,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422912
  decide +kernel

theorem step385581 : Forces 13 101 14 [1,4,10,0,6,0,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315554 : Forces 13 101 13 [1,4,10,0,6,0,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385579⟩, True.intro⟩, step385580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315555 : Forces 13 101 13 [1,4,10,0,6,0,0,8,3,12,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step222268 : Forces 13 101 12 [1,4,10,0,6,0,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315552⟩, True.intro⟩, step315553⟩, step315554⟩, True.intro⟩, True.intro⟩, step315555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144146 : Forces 13 101 11 [1,4,10,0,6,0,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222268
  decide +kernel

theorem step144147 : Forces 13 101 11 [1,4,0,10,6,0,0,8,3,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step315556 : Forces 13 101 13 [1,4,0,0,6,10,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step315557 : Forces 13 101 13 [1,4,12,0,6,10,0,8,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step385582 : Forces 13 101 14 [1,4,0,12,6,10,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385583 : Forces 13 101 14 [1,4,13,12,6,10,0,8,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step385584 : Forces 13 101 14 [1,4,0,12,6,10,13,8,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step385585 : Forces 13 101 14 [1,4,0,12,6,10,0,8,3,13,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step315558 : Forces 13 101 13 [1,4,0,12,6,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385584⟩, True.intro⟩, True.intro⟩, step385585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385586 : Forces 13 101 14 [1,4,0,0,6,10,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step422913 : Forces 13 101 15 [1,4,13,0,6,10,12,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step422914 : Forces 13 101 15 [1,4,13,14,6,10,12,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step422915 : Forces 13 101 15 [1,4,13,0,6,10,12,8,3,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step385587 : Forces 13 101 14 [1,4,13,0,6,10,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385588 : Forces 13 101 14 [1,4,0,13,6,10,12,8,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step385589 : Forces 13 101 14 [1,4,0,0,6,10,12,8,3,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step315559 : Forces 13 101 13 [1,4,0,0,6,10,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385587⟩, step385588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315560 : Forces 13 101 13 [1,4,0,0,6,10,0,8,3,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step222269 : Forces 13 101 12 [1,4,0,0,6,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315557⟩, step315558⟩, True.intro⟩, True.intro⟩, step315559⟩, True.intro⟩, True.intro⟩, step315560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144148 : Forces 13 101 11 [1,4,0,0,6,10,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222269
  decide +kernel

theorem step144149 : Forces 13 101 11 [1,4,0,0,6,0,10,8,3,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step144150 : Forces 13 101 11 [1,4,0,0,6,0,0,8,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step83276 : Forces 13 101 10 [1,4,0,0,6,0,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step144145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144146⟩, step144147⟩, True.intro⟩, step144148⟩, step144149⟩, True.intro⟩, True.intro⟩, step144150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39969 : Forces 13 101 9 [1,4,0,0,6,0,0,8,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83276
  decide +kernel

theorem step39970 : Forces 13 101 9 [1,4,0,0,6,0,0,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18011 : Forces 13 101 8 [1,4,0,0,6,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step39964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39965⟩, step39966⟩, True.intro⟩, step39967⟩, step39968⟩, step39969⟩, True.intro⟩, step39970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18012 : Forces 13 101 8 [1,4,0,0,0,6,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
