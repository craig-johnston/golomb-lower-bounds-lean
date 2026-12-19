import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96370 : Forces 13 101 10 [3,1,0,0,0,7,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96371 : Forces 13 101 10 [3,1,9,0,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step161281 : Forces 13 101 11 [3,1,0,9,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161282 : Forces 13 101 11 [3,1,10,9,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step246321 : Forces 13 101 12 [3,1,0,9,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246322 : Forces 13 101 12 [3,1,11,9,10,7,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342470 : Forces 13 101 13 [3,1,0,9,10,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342471 : Forces 13 101 13 [3,1,12,9,10,7,11,0,5,0,6,2] [] Required := by
  refine priced 10002 [(638,p 0x64c524c928389418420a),(426,p 0x64c524a928388418420a),(213,p 0x19314926420e)] ?_
  decide +kernel

theorem step342472 : Forces 13 101 13 [3,1,0,9,10,7,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342473 : Forces 13 101 13 [3,1,0,9,10,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246323 : Forces 13 101 12 [3,1,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342472⟩, True.intro⟩, step342473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342474 : Forces 13 101 13 [3,1,0,9,10,7,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342475 : Forces 13 101 13 [3,1,12,9,10,7,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342476 : Forces 13 101 13 [3,1,0,9,10,7,12,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step342477 : Forces 13 101 13 [3,1,0,9,10,7,0,11,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246324 : Forces 13 101 12 [3,1,0,9,10,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342476⟩, True.intro⟩, True.intro⟩, step342477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246325 : Forces 13 101 12 [3,1,0,9,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161283 : Forces 13 101 11 [3,1,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246323⟩, step246324⟩, True.intro⟩, step246325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246326 : Forces 13 101 12 [3,1,0,9,0,7,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400497 : Forces 13 101 14 [3,1,11,9,0,7,10,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step400498 : Forces 13 101 14 [3,1,11,9,13,7,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step430774 : Forces 13 101 15 [3,1,11,9,0,7,10,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step430775 : Forces 13 101 15 [3,1,11,9,14,7,10,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step430776 : Forces 13 101 15 [3,1,11,9,0,7,10,13,5,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step400499 : Forces 13 101 14 [3,1,11,9,0,7,10,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400500 : Forces 13 101 14 [3,1,11,9,0,7,10,0,5,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step342478 : Forces 13 101 13 [3,1,11,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400498⟩, True.intro⟩, True.intro⟩, step400499⟩, True.intro⟩, step400500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246327 : Forces 13 101 12 [3,1,11,9,0,7,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342478
  decide +kernel

theorem step342479 : Forces 13 101 13 [3,1,0,9,11,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342480 : Forces 13 101 13 [3,1,12,9,11,7,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step342481 : Forces 13 101 13 [3,1,0,9,11,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342482 : Forces 13 101 13 [3,1,0,9,11,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246328 : Forces 13 101 12 [3,1,0,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342481⟩, True.intro⟩, step342482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342483 : Forces 13 101 13 [3,1,0,9,0,7,10,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342484 : Forces 13 101 13 [3,1,12,9,0,7,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342485 : Forces 13 101 13 [3,1,0,9,12,7,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342486 : Forces 13 101 13 [3,1,0,9,0,7,10,11,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246329 : Forces 13 101 12 [3,1,0,9,0,7,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342484⟩, True.intro⟩, step342485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246330 : Forces 13 101 12 [3,1,0,9,0,7,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step161284 : Forces 13 101 11 [3,1,0,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246327⟩, True.intro⟩, step246328⟩, True.intro⟩, True.intro⟩, step246329⟩, True.intro⟩, step246330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246331 : Forces 13 101 12 [3,1,0,9,0,7,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246332 : Forces 13 101 12 [3,1,11,9,0,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342487 : Forces 13 101 13 [3,1,0,9,11,7,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342488 : Forces 13 101 13 [3,1,12,9,11,7,0,10,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step342489 : Forces 13 101 13 [3,1,0,9,11,7,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342490 : Forces 13 101 13 [3,1,0,9,11,7,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246333 : Forces 13 101 12 [3,1,0,9,11,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342489⟩, True.intro⟩, True.intro⟩, step342490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342491 : Forces 13 101 13 [3,1,0,9,0,7,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342492 : Forces 13 101 13 [3,1,12,9,0,7,11,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step342493 : Forces 13 101 13 [3,1,0,9,12,7,11,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342494 : Forces 13 101 13 [3,1,0,9,0,7,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246334 : Forces 13 101 12 [3,1,0,9,0,7,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342492⟩, True.intro⟩, step342493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246335 : Forces 13 101 12 [3,1,0,9,0,7,0,10,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161285 : Forces 13 101 11 [3,1,0,9,0,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246332⟩, True.intro⟩, step246333⟩, True.intro⟩, step246334⟩, True.intro⟩, True.intro⟩, step246335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161286 : Forces 13 101 11 [3,1,0,9,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step96372 : Forces 13 101 10 [3,1,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161282⟩, True.intro⟩, step161283⟩, True.intro⟩, step161284⟩, step161285⟩, True.intro⟩, step161286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161287 : Forces 13 101 11 [3,1,0,0,9,7,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step342495 : Forces 13 101 13 [3,1,10,0,9,7,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step342496 : Forces 13 101 13 [3,1,10,12,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(638,p 0x19314932992730839439c8),(426,p 0x1931492a990730839439c8),(213,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step400501 : Forces 13 101 14 [3,1,10,0,9,7,12,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443847 : Forces 13 101 16 [3,1,10,13,9,7,12,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443848 : Forces 13 101 16 [3,1,10,13,9,7,12,15,5,0,6,2] [] Required := by
  refine collision 2 5 6 9 32 ?_
  decide +kernel

theorem step443849 : Forces 13 101 16 [3,1,10,13,9,7,12,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430777 : Forces 13 101 15 [3,1,10,13,9,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step443847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443848⟩, True.intro⟩, step443849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400502 : Forces 13 101 14 [3,1,10,13,9,7,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430777
  decide +kernel

theorem step443850 : Forces 13 101 16 [3,1,10,0,9,7,12,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443851 : Forces 13 101 16 [3,1,10,15,9,7,12,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step443852 : Forces 13 101 16 [3,1,10,0,9,7,12,13,5,15,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step430778 : Forces 13 101 15 [3,1,10,0,9,7,12,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400503 : Forces 13 101 14 [3,1,10,0,9,7,12,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430778
  decide +kernel

theorem step400504 : Forces 13 101 14 [3,1,10,0,9,7,12,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342497 : Forces 13 101 13 [3,1,10,0,9,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400503⟩, True.intro⟩, step400504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342498 : Forces 13 101 13 [3,1,10,0,9,7,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step342499 : Forces 13 101 13 [3,1,10,0,9,7,0,0,5,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x1344739858841842082102),(2,p 0x134473982908),(1,p 0x133c73982908)] ?_
  decide +kernel

theorem step246336 : Forces 13 101 12 [3,1,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342496⟩, True.intro⟩, True.intro⟩, step342497⟩, step342498⟩, True.intro⟩, step342499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161288 : Forces 13 101 11 [3,1,10,0,9,7,0,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246336
  decide +kernel

theorem step246337 : Forces 13 101 12 [3,1,0,10,9,7,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246338 : Forces 13 101 12 [3,1,11,10,9,7,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342500 : Forces 13 101 13 [3,1,0,10,9,7,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342501 : Forces 13 101 13 [3,1,12,10,9,7,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step400505 : Forces 13 101 14 [3,1,0,10,9,7,11,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400506 : Forces 13 101 14 [3,1,13,10,9,7,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400507 : Forces 13 101 14 [3,1,0,10,9,7,11,12,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step342502 : Forces 13 101 13 [3,1,0,10,9,7,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step400505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342503 : Forces 13 101 13 [3,1,0,10,9,7,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246339 : Forces 13 101 12 [3,1,0,10,9,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342502⟩, True.intro⟩, step342503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246340 : Forces 13 101 12 [3,1,0,10,9,7,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246341 : Forces 13 101 12 [3,1,0,10,9,7,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161289 : Forces 13 101 11 [3,1,0,10,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246339⟩, step246340⟩, True.intro⟩, step246341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246342 : Forces 13 101 12 [3,1,0,0,9,7,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400508 : Forces 13 101 14 [3,1,11,0,9,7,10,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430779 : Forces 13 101 15 [3,1,11,13,9,7,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430780 : Forces 13 101 15 [3,1,11,13,9,7,10,14,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step430781 : Forces 13 101 15 [3,1,11,13,9,7,10,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step400509 : Forces 13 101 14 [3,1,11,13,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430780⟩, True.intro⟩, step430781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430782 : Forces 13 101 15 [3,1,11,0,9,7,10,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430783 : Forces 13 101 15 [3,1,11,14,9,7,10,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step430784 : Forces 13 101 15 [3,1,11,0,9,7,10,13,5,14,6,2] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step400510 : Forces 13 101 14 [3,1,11,0,9,7,10,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400511 : Forces 13 101 14 [3,1,11,0,9,7,10,0,5,13,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step342504 : Forces 13 101 13 [3,1,11,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400510⟩, True.intro⟩, step400511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246343 : Forces 13 101 12 [3,1,11,0,9,7,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342504
  decide +kernel

theorem step342505 : Forces 13 101 13 [3,1,0,11,9,7,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342506 : Forces 13 101 13 [3,1,12,11,9,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342507 : Forces 13 101 13 [3,1,0,11,9,7,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342508 : Forces 13 101 13 [3,1,0,11,9,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246344 : Forces 13 101 12 [3,1,0,11,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342507⟩, True.intro⟩, step342508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246345 : Forces 13 101 12 [3,1,0,0,9,7,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246346 : Forces 13 101 12 [3,1,0,0,9,7,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step161290 : Forces 13 101 11 [3,1,0,0,9,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246343⟩, step246344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246345⟩, True.intro⟩, step246346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246347 : Forces 13 101 12 [3,1,0,0,9,7,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246348 : Forces 13 101 12 [3,1,11,0,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342509 : Forces 13 101 13 [3,1,0,11,9,7,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342510 : Forces 13 101 13 [3,1,12,11,9,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342511 : Forces 13 101 13 [3,1,0,11,9,7,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342512 : Forces 13 101 13 [3,1,0,11,9,7,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246349 : Forces 13 101 12 [3,1,0,11,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342511⟩, True.intro⟩, True.intro⟩, step342512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342513 : Forces 13 101 13 [3,1,0,0,9,7,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342514 : Forces 13 101 13 [3,1,12,0,9,7,11,10,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342515 : Forces 13 101 13 [3,1,0,12,9,7,11,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342516 : Forces 13 101 13 [3,1,0,0,9,7,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246350 : Forces 13 101 12 [3,1,0,0,9,7,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342514⟩, step342515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246351 : Forces 13 101 12 [3,1,0,0,9,7,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161291 : Forces 13 101 11 [3,1,0,0,9,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246348⟩, step246349⟩, True.intro⟩, True.intro⟩, step246350⟩, True.intro⟩, True.intro⟩, step246351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161292 : Forces 13 101 11 [3,1,0,0,9,7,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step96373 : Forces 13 101 10 [3,1,0,0,9,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161288⟩, step161289⟩, True.intro⟩, True.intro⟩, step161290⟩, step161291⟩, True.intro⟩, step161292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161293 : Forces 13 101 11 [3,1,0,0,0,7,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step342517 : Forces 13 101 13 [3,1,10,0,0,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step400512 : Forces 13 101 14 [3,1,10,12,0,7,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step443853 : Forces 13 101 16 [3,1,10,12,13,7,9,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443854 : Forces 13 101 16 [3,1,10,12,13,7,9,15,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step443855 : Forces 13 101 16 [3,1,10,12,13,7,9,0,5,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430785 : Forces 13 101 15 [3,1,10,12,13,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step443853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443854⟩, True.intro⟩, step443855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400513 : Forces 13 101 14 [3,1,10,12,13,7,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430785
  decide +kernel

theorem step400514 : Forces 13 101 14 [3,1,10,12,0,7,9,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step400515 : Forces 13 101 14 [3,1,10,12,0,7,9,0,5,13,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step342518 : Forces 13 101 13 [3,1,10,12,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400513⟩, True.intro⟩, True.intro⟩, step400514⟩, True.intro⟩, step400515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400516 : Forces 13 101 14 [3,1,10,0,12,7,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443856 : Forces 13 101 16 [3,1,10,13,12,7,9,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443857 : Forces 13 101 16 [3,1,10,13,12,7,9,15,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step443858 : Forces 13 101 16 [3,1,10,13,12,7,9,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430786 : Forces 13 101 15 [3,1,10,13,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step443856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443857⟩, True.intro⟩, step443858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400517 : Forces 13 101 14 [3,1,10,13,12,7,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430786
  decide +kernel

theorem step443859 : Forces 13 101 16 [3,1,10,0,12,7,9,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443860 : Forces 13 101 16 [3,1,10,15,12,7,9,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step443861 : Forces 13 101 16 [3,1,10,0,12,7,9,13,5,15,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step430787 : Forces 13 101 15 [3,1,10,0,12,7,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400518 : Forces 13 101 14 [3,1,10,0,12,7,9,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430787
  decide +kernel

theorem step400519 : Forces 13 101 14 [3,1,10,0,12,7,9,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342519 : Forces 13 101 13 [3,1,10,0,12,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400518⟩, True.intro⟩, step400519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342520 : Forces 13 101 13 [3,1,10,0,0,7,9,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step342521 : Forces 13 101 13 [3,1,10,0,0,7,9,0,5,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x1325071e58841842082102),(1666,p 0x25081a2108)] ?_
  decide +kernel

theorem step246352 : Forces 13 101 12 [3,1,10,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342518⟩, step342519⟩, True.intro⟩, True.intro⟩, step342520⟩, True.intro⟩, step342521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161294 : Forces 13 101 11 [3,1,10,0,0,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246352
  decide +kernel

theorem step246353 : Forces 13 101 12 [3,1,0,10,0,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400520 : Forces 13 101 14 [3,1,11,10,0,7,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step430788 : Forces 13 101 15 [3,1,11,10,13,7,9,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430789 : Forces 13 101 15 [3,1,11,10,13,7,9,14,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step430790 : Forces 13 101 15 [3,1,11,10,13,7,9,0,5,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step400521 : Forces 13 101 14 [3,1,11,10,13,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430789⟩, True.intro⟩, step430790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400522 : Forces 13 101 14 [3,1,11,10,0,7,9,13,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step400523 : Forces 13 101 14 [3,1,11,10,0,7,9,0,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step342522 : Forces 13 101 13 [3,1,11,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400521⟩, True.intro⟩, True.intro⟩, step400522⟩, True.intro⟩, step400523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246354 : Forces 13 101 12 [3,1,11,10,0,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342522
  decide +kernel

theorem step342523 : Forces 13 101 13 [3,1,0,10,11,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342524 : Forces 13 101 13 [3,1,12,10,11,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step342525 : Forces 13 101 13 [3,1,0,10,11,7,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342526 : Forces 13 101 13 [3,1,0,10,11,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246355 : Forces 13 101 12 [3,1,0,10,11,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342525⟩, True.intro⟩, step342526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246356 : Forces 13 101 12 [3,1,0,10,0,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246357 : Forces 13 101 12 [3,1,0,10,0,7,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161295 : Forces 13 101 11 [3,1,0,10,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246354⟩, True.intro⟩, step246355⟩, True.intro⟩, True.intro⟩, step246356⟩, True.intro⟩, step246357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246358 : Forces 13 101 12 [3,1,0,0,10,7,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400524 : Forces 13 101 14 [3,1,11,0,10,7,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430791 : Forces 13 101 15 [3,1,11,13,10,7,9,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430792 : Forces 13 101 15 [3,1,11,13,10,7,9,14,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step430793 : Forces 13 101 15 [3,1,11,13,10,7,9,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step400525 : Forces 13 101 14 [3,1,11,13,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430792⟩, True.intro⟩, step430793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430794 : Forces 13 101 15 [3,1,11,0,10,7,9,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430795 : Forces 13 101 15 [3,1,11,14,10,7,9,13,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step430796 : Forces 13 101 15 [3,1,11,0,10,7,9,13,5,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step400526 : Forces 13 101 14 [3,1,11,0,10,7,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400527 : Forces 13 101 14 [3,1,11,0,10,7,9,0,5,13,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step342527 : Forces 13 101 13 [3,1,11,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400526⟩, True.intro⟩, step400527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246359 : Forces 13 101 12 [3,1,11,0,10,7,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342527
  decide +kernel

theorem step342528 : Forces 13 101 13 [3,1,0,11,10,7,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342529 : Forces 13 101 13 [3,1,12,11,10,7,9,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step342530 : Forces 13 101 13 [3,1,0,11,10,7,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342531 : Forces 13 101 13 [3,1,0,11,10,7,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246360 : Forces 13 101 12 [3,1,0,11,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342530⟩, True.intro⟩, step342531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246361 : Forces 13 101 12 [3,1,0,0,10,7,9,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246362 : Forces 13 101 12 [3,1,0,0,10,7,9,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step161296 : Forces 13 101 11 [3,1,0,0,10,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246359⟩, step246360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246361⟩, True.intro⟩, step246362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246363 : Forces 13 101 12 [3,1,0,0,0,7,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246364 : Forces 13 101 12 [3,1,11,0,0,7,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342532 : Forces 13 101 13 [3,1,0,11,0,7,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342533 : Forces 13 101 13 [3,1,12,11,0,7,9,10,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step342534 : Forces 13 101 13 [3,1,0,11,12,7,9,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step342535 : Forces 13 101 13 [3,1,0,11,0,7,9,10,5,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step246365 : Forces 13 101 12 [3,1,0,11,0,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342533⟩, True.intro⟩, step342534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342536 : Forces 13 101 13 [3,1,0,0,11,7,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342537 : Forces 13 101 13 [3,1,12,0,11,7,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400528 : Forces 13 101 14 [3,1,0,12,11,7,9,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400529 : Forces 13 101 14 [3,1,13,12,11,7,9,10,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step400530 : Forces 13 101 14 [3,1,0,12,11,7,9,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step342538 : Forces 13 101 13 [3,1,0,12,11,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342539 : Forces 13 101 13 [3,1,0,0,11,7,9,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246366 : Forces 13 101 12 [3,1,0,0,11,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342537⟩, step342538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246367 : Forces 13 101 12 [3,1,0,0,0,7,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161297 : Forces 13 101 11 [3,1,0,0,0,7,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246364⟩, step246365⟩, step246366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161298 : Forces 13 101 11 [3,1,0,0,0,7,9,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step96374 : Forces 13 101 10 [3,1,0,0,0,7,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161294⟩, step161295⟩, step161296⟩, True.intro⟩, True.intro⟩, step161297⟩, True.intro⟩, step161298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161299 : Forces 13 101 11 [3,1,0,0,0,7,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161300 : Forces 13 101 11 [3,1,10,0,0,7,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step246368 : Forces 13 101 12 [3,1,0,10,0,7,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step400531 : Forces 13 101 14 [3,1,11,10,0,7,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step400532 : Forces 13 101 14 [3,1,11,10,13,7,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step400533 : Forces 13 101 14 [3,1,11,10,0,7,13,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step400534 : Forces 13 101 14 [3,1,11,10,0,7,0,9,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step342540 : Forces 13 101 13 [3,1,11,10,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400532⟩, True.intro⟩, step400533⟩, True.intro⟩, True.intro⟩, step400534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246369 : Forces 13 101 12 [3,1,11,10,0,7,0,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342540
  decide +kernel

theorem step342541 : Forces 13 101 13 [3,1,0,10,11,7,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342542 : Forces 13 101 13 [3,1,12,10,11,7,0,9,5,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step342543 : Forces 13 101 13 [3,1,0,10,11,7,12,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342544 : Forces 13 101 13 [3,1,0,10,11,7,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246370 : Forces 13 101 12 [3,1,0,10,11,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342543⟩, True.intro⟩, True.intro⟩, step342544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342545 : Forces 13 101 13 [3,1,0,10,0,7,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step443862 : Forces 13 101 16 [3,1,12,10,0,7,11,9,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443863 : Forces 13 101 16 [3,1,12,10,15,7,11,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step443864 : Forces 13 101 16 [3,1,12,10,0,7,11,9,5,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430797 : Forces 13 101 15 [3,1,12,10,0,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step443862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400535 : Forces 13 101 14 [3,1,12,10,0,7,11,9,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430797
  decide +kernel

theorem step342546 : Forces 13 101 13 [3,1,12,10,0,7,11,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400535
  decide +kernel

theorem step400536 : Forces 13 101 14 [3,1,0,10,12,7,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400537 : Forces 13 101 14 [3,1,13,10,12,7,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400538 : Forces 13 101 14 [3,1,0,10,12,7,11,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342547 : Forces 13 101 13 [3,1,0,10,12,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342548 : Forces 13 101 13 [3,1,0,10,0,7,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246371 : Forces 13 101 12 [3,1,0,10,0,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342546⟩, True.intro⟩, step342547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246372 : Forces 13 101 12 [3,1,0,10,0,7,0,9,5,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161301 : Forces 13 101 11 [3,1,0,10,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246369⟩, True.intro⟩, step246370⟩, True.intro⟩, step246371⟩, True.intro⟩, True.intro⟩, step246372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246373 : Forces 13 101 12 [3,1,0,0,10,7,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246374 : Forces 13 101 12 [3,1,11,0,10,7,0,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step342549 : Forces 13 101 13 [3,1,0,11,10,7,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342550 : Forces 13 101 13 [3,1,12,11,10,7,0,9,5,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step342551 : Forces 13 101 13 [3,1,0,11,10,7,12,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step342552 : Forces 13 101 13 [3,1,0,11,10,7,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246375 : Forces 13 101 12 [3,1,0,11,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342551⟩, True.intro⟩, True.intro⟩, step342552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342553 : Forces 13 101 13 [3,1,0,0,10,7,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443865 : Forces 13 101 16 [3,1,12,0,10,7,11,9,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443866 : Forces 13 101 16 [3,1,12,15,10,7,11,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step443867 : Forces 13 101 16 [3,1,12,0,10,7,11,9,5,15,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step430798 : Forces 13 101 15 [3,1,12,0,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step443865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400539 : Forces 13 101 14 [3,1,12,0,10,7,11,9,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430798
  decide +kernel

theorem step342554 : Forces 13 101 13 [3,1,12,0,10,7,11,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400539
  decide +kernel

theorem step400540 : Forces 13 101 14 [3,1,0,12,10,7,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400541 : Forces 13 101 14 [3,1,13,12,10,7,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400542 : Forces 13 101 14 [3,1,0,12,10,7,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342555 : Forces 13 101 13 [3,1,0,12,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342556 : Forces 13 101 13 [3,1,0,0,10,7,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246376 : Forces 13 101 12 [3,1,0,0,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342554⟩, step342555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246377 : Forces 13 101 12 [3,1,0,0,10,7,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step161302 : Forces 13 101 11 [3,1,0,0,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246374⟩, step246375⟩, True.intro⟩, True.intro⟩, step246376⟩, True.intro⟩, True.intro⟩, step246377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246378 : Forces 13 101 12 [3,1,0,0,0,7,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246379 : Forces 13 101 12 [3,1,11,0,0,7,10,9,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step342557 : Forces 13 101 13 [3,1,0,11,0,7,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342558 : Forces 13 101 13 [3,1,12,11,0,7,10,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step342559 : Forces 13 101 13 [3,1,0,11,12,7,10,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step342560 : Forces 13 101 13 [3,1,0,11,0,7,10,9,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246380 : Forces 13 101 12 [3,1,0,11,0,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342558⟩, True.intro⟩, step342559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342561 : Forces 13 101 13 [3,1,0,0,11,7,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342562 : Forces 13 101 13 [3,1,12,0,11,7,10,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400543 : Forces 13 101 14 [3,1,0,12,11,7,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400544 : Forces 13 101 14 [3,1,13,12,11,7,10,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400545 : Forces 13 101 14 [3,1,0,12,11,7,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step342563 : Forces 13 101 13 [3,1,0,12,11,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342564 : Forces 13 101 13 [3,1,0,0,11,7,10,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246381 : Forces 13 101 12 [3,1,0,0,11,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342562⟩, step342563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246382 : Forces 13 101 12 [3,1,0,0,0,7,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161303 : Forces 13 101 11 [3,1,0,0,0,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246379⟩, step246380⟩, step246381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161304 : Forces 13 101 11 [3,1,0,0,0,7,0,9,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96375 : Forces 13 101 10 [3,1,0,0,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step161299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161300⟩, step161301⟩, step161302⟩, True.intro⟩, step161303⟩, True.intro⟩, True.intro⟩, step161304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96376 : Forces 13 101 10 [3,1,0,0,0,7,0,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47004 : Forces 13 101 9 [3,1,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step96370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96371⟩, step96372⟩, step96373⟩, True.intro⟩, step96374⟩, step96375⟩, True.intro⟩, step96376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20503 : Forces 13 101 8 [3,1,0,0,0,7,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47004
  decide +kernel

end Pure13L101
