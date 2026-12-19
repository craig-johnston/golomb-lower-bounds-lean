import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step149511 : Forces 13 101 11 [1,6,0,9,4,0,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step149512 : Forces 13 101 11 [1,6,10,9,4,0,0,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step228130 : Forces 13 101 12 [1,6,0,9,4,10,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step228131 : Forces 13 101 12 [1,6,11,9,4,10,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step321524 : Forces 13 101 13 [1,6,0,9,4,10,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321525 : Forces 13 101 13 [1,6,12,9,4,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step321526 : Forces 13 101 13 [1,6,0,9,4,10,11,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step321527 : Forces 13 101 13 [1,6,0,9,4,10,11,0,8,12,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step228132 : Forces 13 101 12 [1,6,0,9,4,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321526⟩, True.intro⟩, step321527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321528 : Forces 13 101 13 [1,6,0,9,4,10,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321529 : Forces 13 101 13 [1,6,12,9,4,10,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321530 : Forces 13 101 13 [1,6,0,9,4,10,12,11,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step321531 : Forces 13 101 13 [1,6,0,9,4,10,0,11,8,12,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step228133 : Forces 13 101 12 [1,6,0,9,4,10,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321530⟩, True.intro⟩, True.intro⟩, step321531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228134 : Forces 13 101 12 [1,6,0,9,4,10,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149513 : Forces 13 101 11 [1,6,0,9,4,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228132⟩, step228133⟩, True.intro⟩, step228134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228135 : Forces 13 101 12 [1,6,0,9,4,0,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228136 : Forces 13 101 12 [1,6,11,9,4,0,10,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step321532 : Forces 13 101 13 [1,6,0,9,4,11,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321533 : Forces 13 101 13 [1,6,12,9,4,11,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step425511 : Forces 13 101 15 [1,6,0,9,4,11,10,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425512 : Forces 13 101 15 [1,6,14,9,4,11,10,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425513 : Forces 13 101 15 [1,6,0,9,4,11,10,12,8,14,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step389249 : Forces 13 101 14 [1,6,0,9,4,11,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step425511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321534 : Forces 13 101 13 [1,6,0,9,4,11,10,12,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389249
  decide +kernel

theorem step321535 : Forces 13 101 13 [1,6,0,9,4,11,10,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228137 : Forces 13 101 12 [1,6,0,9,4,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321534⟩, True.intro⟩, step321535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321536 : Forces 13 101 13 [1,6,0,9,4,0,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321537 : Forces 13 101 13 [1,6,12,9,4,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step425514 : Forces 13 101 15 [1,6,0,9,4,12,10,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425515 : Forces 13 101 15 [1,6,14,9,4,12,10,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step425516 : Forces 13 101 15 [1,6,0,9,4,12,10,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389250 : Forces 13 101 14 [1,6,0,9,4,12,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step425514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321538 : Forces 13 101 13 [1,6,0,9,4,12,10,11,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389250
  decide +kernel

theorem step425517 : Forces 13 101 15 [1,6,0,9,4,0,10,11,8,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425518 : Forces 13 101 15 [1,6,14,9,4,0,10,11,8,12,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step448525 : Forces 13 101 17 [1,6,0,9,4,14,10,11,8,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448526 : Forces 13 101 17 [1,6,16,9,4,14,10,11,8,12,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step441971 : Forces 13 101 16 [1,6,0,9,4,14,10,11,8,12,3,2] [] Required := by
  refine splitGap ?_ step448525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425519 : Forces 13 101 15 [1,6,0,9,4,14,10,11,8,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441971
  decide +kernel

theorem step389251 : Forces 13 101 14 [1,6,0,9,4,0,10,11,8,12,3,2] [] Required := by
  refine splitGap ?_ step425517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425518⟩, True.intro⟩, True.intro⟩, step425519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321539 : Forces 13 101 13 [1,6,0,9,4,0,10,11,8,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389251
  decide +kernel

theorem step228138 : Forces 13 101 12 [1,6,0,9,4,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321537⟩, True.intro⟩, True.intro⟩, step321538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321540 : Forces 13 101 13 [1,6,0,9,4,0,10,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321541 : Forces 13 101 13 [1,6,12,9,4,0,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step321542 : Forces 13 101 13 [1,6,0,9,4,12,10,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step321543 : Forces 13 101 13 [1,6,0,9,4,0,10,12,8,11,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step228139 : Forces 13 101 12 [1,6,0,9,4,0,10,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step321540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321541⟩, True.intro⟩, True.intro⟩, step321542⟩, True.intro⟩, step321543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149514 : Forces 13 101 11 [1,6,0,9,4,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228136⟩, True.intro⟩, True.intro⟩, step228137⟩, True.intro⟩, step228138⟩, True.intro⟩, step228139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228140 : Forces 13 101 12 [1,6,0,9,4,0,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step228141 : Forces 13 101 12 [1,6,11,9,4,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321544 : Forces 13 101 13 [1,6,0,9,4,11,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321545 : Forces 13 101 13 [1,6,12,9,4,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425520 : Forces 13 101 15 [1,6,0,9,4,11,12,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425521 : Forces 13 101 15 [1,6,14,9,4,11,12,10,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step425522 : Forces 13 101 15 [1,6,0,9,4,11,12,10,8,14,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step389252 : Forces 13 101 14 [1,6,0,9,4,11,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step425520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321546 : Forces 13 101 13 [1,6,0,9,4,11,12,10,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389252
  decide +kernel

theorem step321547 : Forces 13 101 13 [1,6,0,9,4,11,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228142 : Forces 13 101 12 [1,6,0,9,4,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321546⟩, True.intro⟩, True.intro⟩, step321547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321548 : Forces 13 101 13 [1,6,0,9,4,0,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321549 : Forces 13 101 13 [1,6,12,9,4,0,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425523 : Forces 13 101 15 [1,6,0,9,4,12,11,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425524 : Forces 13 101 15 [1,6,14,9,4,12,11,10,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step425525 : Forces 13 101 15 [1,6,0,9,4,12,11,10,8,14,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step389253 : Forces 13 101 14 [1,6,0,9,4,12,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step425523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321550 : Forces 13 101 13 [1,6,0,9,4,12,11,10,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389253
  decide +kernel

theorem step425526 : Forces 13 101 15 [1,6,0,9,4,0,11,10,8,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425527 : Forces 13 101 15 [1,6,14,9,4,0,11,10,8,12,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step425528 : Forces 13 101 15 [1,6,0,9,4,14,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step389254 : Forces 13 101 14 [1,6,0,9,4,0,11,10,8,12,3,2] [] Required := by
  refine splitGap ?_ step425526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425527⟩, True.intro⟩, True.intro⟩, step425528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321551 : Forces 13 101 13 [1,6,0,9,4,0,11,10,8,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389254
  decide +kernel

theorem step228143 : Forces 13 101 12 [1,6,0,9,4,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321549⟩, True.intro⟩, True.intro⟩, step321550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321552 : Forces 13 101 13 [1,6,0,9,4,0,0,10,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step321553 : Forces 13 101 13 [1,6,12,9,4,0,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step321554 : Forces 13 101 13 [1,6,0,9,4,12,0,10,8,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step321555 : Forces 13 101 13 [1,6,0,9,4,0,12,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step228144 : Forces 13 101 12 [1,6,0,9,4,0,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step321552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321553⟩, True.intro⟩, True.intro⟩, step321554⟩, step321555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149515 : Forces 13 101 11 [1,6,0,9,4,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228141⟩, True.intro⟩, True.intro⟩, step228142⟩, step228143⟩, True.intro⟩, True.intro⟩, step228144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149516 : Forces 13 101 11 [1,6,0,9,4,0,0,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87517 : Forces 13 101 10 [1,6,0,9,4,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149512⟩, True.intro⟩, True.intro⟩, step149513⟩, step149514⟩, step149515⟩, True.intro⟩, step149516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149517 : Forces 13 101 11 [1,6,0,0,4,9,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step228145 : Forces 13 101 12 [1,6,10,0,4,9,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step228146 : Forces 13 101 12 [1,6,10,11,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step321556 : Forces 13 101 13 [1,6,10,0,4,9,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321557 : Forces 13 101 13 [1,6,10,12,4,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step321558 : Forces 13 101 13 [1,6,10,0,4,9,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321559 : Forces 13 101 13 [1,6,10,0,4,9,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228147 : Forces 13 101 12 [1,6,10,0,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321558⟩, True.intro⟩, step321559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321560 : Forces 13 101 13 [1,6,10,0,4,9,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321561 : Forces 13 101 13 [1,6,10,12,4,9,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step425529 : Forces 13 101 15 [1,6,10,0,4,9,12,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425530 : Forces 13 101 15 [1,6,10,14,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step425531 : Forces 13 101 15 [1,6,10,0,4,9,12,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389255 : Forces 13 101 14 [1,6,10,0,4,9,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step425529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321562 : Forces 13 101 13 [1,6,10,0,4,9,12,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389255
  decide +kernel

theorem step321563 : Forces 13 101 13 [1,6,10,0,4,9,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228148 : Forces 13 101 12 [1,6,10,0,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321561⟩, True.intro⟩, True.intro⟩, step321562⟩, True.intro⟩, True.intro⟩, step321563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228149 : Forces 13 101 12 [1,6,10,0,4,9,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149518 : Forces 13 101 11 [1,6,10,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228146⟩, True.intro⟩, True.intro⟩, step228147⟩, step228148⟩, True.intro⟩, step228149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228150 : Forces 13 101 12 [1,6,0,10,4,9,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step228151 : Forces 13 101 12 [1,6,11,10,4,9,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step321564 : Forces 13 101 13 [1,6,0,10,4,9,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321565 : Forces 13 101 13 [1,6,12,10,4,9,11,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step321566 : Forces 13 101 13 [1,6,0,10,4,9,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321567 : Forces 13 101 13 [1,6,0,10,4,9,11,0,8,12,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step228152 : Forces 13 101 12 [1,6,0,10,4,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321566⟩, True.intro⟩, step321567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321568 : Forces 13 101 13 [1,6,0,10,4,9,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321569 : Forces 13 101 13 [1,6,12,10,4,9,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321570 : Forces 13 101 13 [1,6,0,10,4,9,12,11,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step321571 : Forces 13 101 13 [1,6,0,10,4,9,0,11,8,12,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step228153 : Forces 13 101 12 [1,6,0,10,4,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321570⟩, True.intro⟩, True.intro⟩, step321571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228154 : Forces 13 101 12 [1,6,0,10,4,9,0,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149519 : Forces 13 101 11 [1,6,0,10,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228152⟩, step228153⟩, True.intro⟩, step228154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228155 : Forces 13 101 12 [1,6,0,0,4,9,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step321572 : Forces 13 101 13 [1,6,11,0,4,9,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321573 : Forces 13 101 13 [1,6,11,12,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step425532 : Forces 13 101 15 [1,6,11,0,4,9,10,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425533 : Forces 13 101 15 [1,6,11,14,4,9,10,12,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step425534 : Forces 13 101 15 [1,6,11,0,4,9,10,12,8,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389256 : Forces 13 101 14 [1,6,11,0,4,9,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step425532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321574 : Forces 13 101 13 [1,6,11,0,4,9,10,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389256
  decide +kernel

theorem step321575 : Forces 13 101 13 [1,6,11,0,4,9,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228156 : Forces 13 101 12 [1,6,11,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321574⟩, True.intro⟩, step321575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321576 : Forces 13 101 13 [1,6,0,11,4,9,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321577 : Forces 13 101 13 [1,6,12,11,4,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step425535 : Forces 13 101 15 [1,6,0,11,4,9,10,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425536 : Forces 13 101 15 [1,6,14,11,4,9,10,12,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425537 : Forces 13 101 15 [1,6,0,11,4,9,10,12,8,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389257 : Forces 13 101 14 [1,6,0,11,4,9,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step425535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321578 : Forces 13 101 13 [1,6,0,11,4,9,10,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389257
  decide +kernel

theorem step321579 : Forces 13 101 13 [1,6,0,11,4,9,10,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228157 : Forces 13 101 12 [1,6,0,11,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321578⟩, True.intro⟩, step321579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228158 : Forces 13 101 12 [1,6,0,0,4,9,10,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step228159 : Forces 13 101 12 [1,6,0,0,4,9,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149520 : Forces 13 101 11 [1,6,0,0,4,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228156⟩, step228157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228158⟩, True.intro⟩, step228159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228160 : Forces 13 101 12 [1,6,0,0,4,9,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step228161 : Forces 13 101 12 [1,6,11,0,4,9,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321580 : Forces 13 101 13 [1,6,0,11,4,9,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321581 : Forces 13 101 13 [1,6,12,11,4,9,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425538 : Forces 13 101 15 [1,6,0,11,4,9,12,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425539 : Forces 13 101 15 [1,6,14,11,4,9,12,10,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step425540 : Forces 13 101 15 [1,6,0,11,4,9,12,10,8,14,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step389258 : Forces 13 101 14 [1,6,0,11,4,9,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step425538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321582 : Forces 13 101 13 [1,6,0,11,4,9,12,10,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389258
  decide +kernel

theorem step321583 : Forces 13 101 13 [1,6,0,11,4,9,0,10,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228162 : Forces 13 101 12 [1,6,0,11,4,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321582⟩, True.intro⟩, True.intro⟩, step321583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321584 : Forces 13 101 13 [1,6,0,0,4,9,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321585 : Forces 13 101 13 [1,6,12,0,4,9,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425541 : Forces 13 101 15 [1,6,0,12,4,9,11,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425542 : Forces 13 101 15 [1,6,14,12,4,9,11,10,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step425543 : Forces 13 101 15 [1,6,0,12,4,9,11,10,8,14,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step389259 : Forces 13 101 14 [1,6,0,12,4,9,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step425541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321586 : Forces 13 101 13 [1,6,0,12,4,9,11,10,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389259
  decide +kernel

theorem step321587 : Forces 13 101 13 [1,6,0,0,4,9,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step228163 : Forces 13 101 12 [1,6,0,0,4,9,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321585⟩, step321586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321588 : Forces 13 101 13 [1,6,0,0,4,9,0,10,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step321589 : Forces 13 101 13 [1,6,12,0,4,9,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step321590 : Forces 13 101 13 [1,6,0,12,4,9,0,10,8,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321591 : Forces 13 101 13 [1,6,0,0,4,9,12,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step228164 : Forces 13 101 12 [1,6,0,0,4,9,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step321588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321589⟩, step321590⟩, True.intro⟩, True.intro⟩, step321591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149521 : Forces 13 101 11 [1,6,0,0,4,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228161⟩, step228162⟩, True.intro⟩, True.intro⟩, step228163⟩, True.intro⟩, True.intro⟩, step228164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149522 : Forces 13 101 11 [1,6,0,0,4,9,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87518 : Forces 13 101 10 [1,6,0,0,4,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149518⟩, step149519⟩, True.intro⟩, True.intro⟩, step149520⟩, step149521⟩, True.intro⟩, step149522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149523 : Forces 13 101 11 [1,6,0,0,4,0,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228165 : Forces 13 101 12 [1,6,10,0,4,0,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step321592 : Forces 13 101 13 [1,6,10,11,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step321593 : Forces 13 101 13 [1,6,10,11,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step321594 : Forces 13 101 13 [1,6,10,11,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step321595 : Forces 13 101 13 [1,6,10,11,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228166 : Forces 13 101 12 [1,6,10,11,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321593⟩, True.intro⟩, step321594⟩, True.intro⟩, step321595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321596 : Forces 13 101 13 [1,6,10,0,4,11,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321597 : Forces 13 101 13 [1,6,10,12,4,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step321598 : Forces 13 101 13 [1,6,10,0,4,11,9,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321599 : Forces 13 101 13 [1,6,10,0,4,11,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228167 : Forces 13 101 12 [1,6,10,0,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321598⟩, True.intro⟩, step321599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321600 : Forces 13 101 13 [1,6,10,0,4,0,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321601 : Forces 13 101 13 [1,6,10,12,4,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step321602 : Forces 13 101 13 [1,6,10,0,4,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step321603 : Forces 13 101 13 [1,6,10,0,4,0,9,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228168 : Forces 13 101 12 [1,6,10,0,4,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321601⟩, True.intro⟩, step321602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228169 : Forces 13 101 12 [1,6,10,0,4,0,9,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149524 : Forces 13 101 11 [1,6,10,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228166⟩, True.intro⟩, step228167⟩, True.intro⟩, step228168⟩, True.intro⟩, step228169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228170 : Forces 13 101 12 [1,6,0,10,4,0,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321604 : Forces 13 101 13 [1,6,11,10,4,0,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step321605 : Forces 13 101 13 [1,6,11,10,4,12,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step321606 : Forces 13 101 13 [1,6,11,10,4,0,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step321607 : Forces 13 101 13 [1,6,11,10,4,0,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228171 : Forces 13 101 12 [1,6,11,10,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321605⟩, True.intro⟩, step321606⟩, True.intro⟩, step321607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321608 : Forces 13 101 13 [1,6,0,10,4,11,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321609 : Forces 13 101 13 [1,6,12,10,4,11,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step321610 : Forces 13 101 13 [1,6,0,10,4,11,9,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321611 : Forces 13 101 13 [1,6,0,10,4,11,9,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228172 : Forces 13 101 12 [1,6,0,10,4,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321610⟩, True.intro⟩, step321611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321612 : Forces 13 101 13 [1,6,0,10,4,0,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321613 : Forces 13 101 13 [1,6,12,10,4,0,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step389260 : Forces 13 101 14 [1,6,0,10,4,12,9,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389261 : Forces 13 101 14 [1,6,13,10,4,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step389262 : Forces 13 101 14 [1,6,0,10,4,12,9,11,8,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321614 : Forces 13 101 13 [1,6,0,10,4,12,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step389260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321615 : Forces 13 101 13 [1,6,0,10,4,0,9,11,8,12,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step228173 : Forces 13 101 12 [1,6,0,10,4,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step321612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321613⟩, True.intro⟩, True.intro⟩, step321614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228174 : Forces 13 101 12 [1,6,0,10,4,0,9,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149525 : Forces 13 101 11 [1,6,0,10,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228171⟩, True.intro⟩, True.intro⟩, step228172⟩, True.intro⟩, step228173⟩, True.intro⟩, step228174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228175 : Forces 13 101 12 [1,6,0,0,4,10,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step321616 : Forces 13 101 13 [1,6,11,0,4,10,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321617 : Forces 13 101 13 [1,6,11,12,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step389263 : Forces 13 101 14 [1,6,11,0,4,10,9,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389264 : Forces 13 101 14 [1,6,11,13,4,10,9,12,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step389265 : Forces 13 101 14 [1,6,11,0,4,10,9,12,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step321618 : Forces 13 101 13 [1,6,11,0,4,10,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step389263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321619 : Forces 13 101 13 [1,6,11,0,4,10,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228176 : Forces 13 101 12 [1,6,11,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321618⟩, True.intro⟩, step321619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321620 : Forces 13 101 13 [1,6,0,11,4,10,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321621 : Forces 13 101 13 [1,6,12,11,4,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389266 : Forces 13 101 14 [1,6,0,11,4,10,9,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389267 : Forces 13 101 14 [1,6,13,11,4,10,9,12,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389268 : Forces 13 101 14 [1,6,0,11,4,10,9,12,8,13,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step321622 : Forces 13 101 13 [1,6,0,11,4,10,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step389266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321623 : Forces 13 101 13 [1,6,0,11,4,10,9,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228177 : Forces 13 101 12 [1,6,0,11,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step321620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321622⟩, True.intro⟩, step321623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228178 : Forces 13 101 12 [1,6,0,0,4,10,9,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step228179 : Forces 13 101 12 [1,6,0,0,4,10,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149526 : Forces 13 101 11 [1,6,0,0,4,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228176⟩, step228177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228178⟩, True.intro⟩, step228179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228180 : Forces 13 101 12 [1,6,0,0,4,0,9,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228181 : Forces 13 101 12 [1,6,11,0,4,0,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321624 : Forces 13 101 13 [1,6,0,11,4,0,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321625 : Forces 13 101 13 [1,6,12,11,4,0,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321626 : Forces 13 101 13 [1,6,0,11,4,12,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321627 : Forces 13 101 13 [1,6,0,11,4,0,9,10,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228182 : Forces 13 101 12 [1,6,0,11,4,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321625⟩, True.intro⟩, True.intro⟩, step321626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321628 : Forces 13 101 13 [1,6,0,0,4,11,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321629 : Forces 13 101 13 [1,6,12,0,4,11,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step321630 : Forces 13 101 13 [1,6,0,12,4,11,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321631 : Forces 13 101 13 [1,6,0,0,4,11,9,10,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228183 : Forces 13 101 12 [1,6,0,0,4,11,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step321628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321629⟩, step321630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228184 : Forces 13 101 12 [1,6,0,0,4,0,9,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149527 : Forces 13 101 11 [1,6,0,0,4,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228181⟩, step228182⟩, True.intro⟩, step228183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228185 : Forces 13 101 12 [1,6,0,0,4,0,9,0,8,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228186 : Forces 13 101 12 [1,6,11,0,4,0,9,0,8,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step228187 : Forces 13 101 12 [1,6,0,11,4,0,9,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228188 : Forces 13 101 12 [1,6,0,0,4,11,9,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step321632 : Forces 13 101 13 [1,6,0,0,4,0,9,11,8,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321633 : Forces 13 101 13 [1,6,12,0,4,0,9,11,8,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step425544 : Forces 13 101 15 [1,6,0,12,4,0,9,11,8,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425545 : Forces 13 101 15 [1,6,14,12,4,0,9,11,8,10,3,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step425546 : Forces 13 101 15 [1,6,0,12,4,14,9,11,8,10,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step389269 : Forces 13 101 14 [1,6,0,12,4,0,9,11,8,10,3,2] [] Required := by
  refine splitGap ?_ step425544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425545⟩, True.intro⟩, True.intro⟩, step425546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321634 : Forces 13 101 13 [1,6,0,12,4,0,9,11,8,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389269
  decide +kernel

theorem step321635 : Forces 13 101 13 [1,6,0,0,4,12,9,11,8,10,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step228189 : Forces 13 101 12 [1,6,0,0,4,0,9,11,8,10,3,2] [] Required := by
  refine splitGap ?_ step321632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321633⟩, step321634⟩, True.intro⟩, step321635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149528 : Forces 13 101 11 [1,6,0,0,4,0,9,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step228185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228186⟩, step228187⟩, True.intro⟩, step228188⟩, True.intro⟩, step228189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87519 : Forces 13 101 10 [1,6,0,0,4,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149524⟩, step149525⟩, True.intro⟩, step149526⟩, True.intro⟩, step149527⟩, True.intro⟩, step149528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149529 : Forces 13 101 11 [1,6,0,0,4,0,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step149530 : Forces 13 101 11 [1,6,10,0,4,0,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228190 : Forces 13 101 12 [1,6,0,10,4,0,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step228191 : Forces 13 101 12 [1,6,11,10,4,0,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321636 : Forces 13 101 13 [1,6,0,10,4,11,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321637 : Forces 13 101 13 [1,6,12,10,4,11,0,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step389270 : Forces 13 101 14 [1,6,0,10,4,11,12,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389271 : Forces 13 101 14 [1,6,13,10,4,11,12,9,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step389272 : Forces 13 101 14 [1,6,0,10,4,11,12,9,8,13,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step321638 : Forces 13 101 13 [1,6,0,10,4,11,12,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321639 : Forces 13 101 13 [1,6,0,10,4,11,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228192 : Forces 13 101 12 [1,6,0,10,4,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321638⟩, True.intro⟩, True.intro⟩, step321639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321640 : Forces 13 101 13 [1,6,0,10,4,0,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321641 : Forces 13 101 13 [1,6,12,10,4,0,11,9,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step389273 : Forces 13 101 14 [1,6,0,10,4,12,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389274 : Forces 13 101 14 [1,6,13,10,4,12,11,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389275 : Forces 13 101 14 [1,6,0,10,4,12,11,9,8,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321642 : Forces 13 101 13 [1,6,0,10,4,12,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321643 : Forces 13 101 13 [1,6,0,10,4,0,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228193 : Forces 13 101 12 [1,6,0,10,4,0,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321641⟩, True.intro⟩, True.intro⟩, step321642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228194 : Forces 13 101 12 [1,6,0,10,4,0,0,9,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149531 : Forces 13 101 11 [1,6,0,10,4,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step228190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228191⟩, True.intro⟩, True.intro⟩, step228192⟩, step228193⟩, True.intro⟩, True.intro⟩, step228194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228195 : Forces 13 101 12 [1,6,0,0,4,10,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step228196 : Forces 13 101 12 [1,6,11,0,4,10,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321644 : Forces 13 101 13 [1,6,0,11,4,10,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389276 : Forces 13 101 14 [1,6,12,11,4,10,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step389277 : Forces 13 101 14 [1,6,12,11,4,10,13,9,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step389278 : Forces 13 101 14 [1,6,12,11,4,10,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321645 : Forces 13 101 13 [1,6,12,11,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389277⟩, True.intro⟩, True.intro⟩, step389278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389279 : Forces 13 101 14 [1,6,0,11,4,10,12,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389280 : Forces 13 101 14 [1,6,13,11,4,10,12,9,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step389281 : Forces 13 101 14 [1,6,0,11,4,10,12,9,8,13,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step321646 : Forces 13 101 13 [1,6,0,11,4,10,12,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321647 : Forces 13 101 13 [1,6,0,11,4,10,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228197 : Forces 13 101 12 [1,6,0,11,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321646⟩, True.intro⟩, True.intro⟩, step321647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321648 : Forces 13 101 13 [1,6,0,0,4,10,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389282 : Forces 13 101 14 [1,6,12,0,4,10,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389283 : Forces 13 101 14 [1,6,12,13,4,10,11,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step389284 : Forces 13 101 14 [1,6,12,0,4,10,11,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321649 : Forces 13 101 13 [1,6,12,0,4,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389285 : Forces 13 101 14 [1,6,0,12,4,10,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389286 : Forces 13 101 14 [1,6,13,12,4,10,11,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389287 : Forces 13 101 14 [1,6,0,12,4,10,11,9,8,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321650 : Forces 13 101 13 [1,6,0,12,4,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step389285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321651 : Forces 13 101 13 [1,6,0,0,4,10,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228198 : Forces 13 101 12 [1,6,0,0,4,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321649⟩, step321650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228199 : Forces 13 101 12 [1,6,0,0,4,10,0,9,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149532 : Forces 13 101 11 [1,6,0,0,4,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step228195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228196⟩, step228197⟩, True.intro⟩, True.intro⟩, step228198⟩, True.intro⟩, True.intro⟩, step228199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228200 : Forces 13 101 12 [1,6,0,0,4,0,10,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step228201 : Forces 13 101 12 [1,6,11,0,4,0,10,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step321652 : Forces 13 101 13 [1,6,0,11,4,0,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321653 : Forces 13 101 13 [1,6,12,11,4,0,10,9,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step321654 : Forces 13 101 13 [1,6,0,11,4,12,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321655 : Forces 13 101 13 [1,6,0,11,4,0,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228202 : Forces 13 101 12 [1,6,0,11,4,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321653⟩, True.intro⟩, True.intro⟩, step321654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321656 : Forces 13 101 13 [1,6,0,0,4,11,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321657 : Forces 13 101 13 [1,6,12,0,4,11,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321658 : Forces 13 101 13 [1,6,0,12,4,11,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321659 : Forces 13 101 13 [1,6,0,0,4,11,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228203 : Forces 13 101 12 [1,6,0,0,4,11,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step321656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321657⟩, step321658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228204 : Forces 13 101 12 [1,6,0,0,4,0,10,9,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149533 : Forces 13 101 11 [1,6,0,0,4,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step228200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228201⟩, step228202⟩, True.intro⟩, step228203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149534 : Forces 13 101 11 [1,6,0,0,4,0,0,9,8,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x1134631458e18c4)] ?_
  decide +kernel

theorem step87520 : Forces 13 101 10 [1,6,0,0,4,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step149529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149530⟩, step149531⟩, True.intro⟩, step149532⟩, step149533⟩, True.intro⟩, True.intro⟩, step149534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87521 : Forces 13 101 10 [1,6,0,0,4,0,0,0,8,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
