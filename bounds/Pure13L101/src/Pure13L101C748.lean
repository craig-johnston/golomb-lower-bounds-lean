import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121892 : Forces 13 101 11 [1,7,0,9,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step194522 : Forces 13 101 12 [1,7,10,9,6,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step194523 : Forces 13 101 12 [1,7,10,9,6,11,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step194524 : Forces 13 101 12 [1,7,10,9,6,0,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194525 : Forces 13 101 12 [1,7,10,9,6,0,0,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step194526 : Forces 13 101 12 [1,7,10,9,6,0,0,4,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step121893 : Forces 13 101 11 [1,7,10,9,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194523⟩, step194524⟩, True.intro⟩, step194525⟩, step194526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194527 : Forces 13 101 12 [1,7,0,9,6,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194528 : Forces 13 101 12 [1,7,11,9,6,10,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194529 : Forces 13 101 12 [1,7,0,9,6,10,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194530 : Forces 13 101 12 [1,7,0,9,6,10,0,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step194531 : Forces 13 101 12 [1,7,0,9,6,10,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121894 : Forces 13 101 11 [1,7,0,9,6,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194529⟩, True.intro⟩, step194530⟩, step194531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194532 : Forces 13 101 12 [1,7,0,9,6,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283286 : Forces 13 101 13 [1,7,11,9,6,0,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step283287 : Forces 13 101 13 [1,7,11,9,6,12,10,4,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step283288 : Forces 13 101 13 [1,7,11,9,6,0,10,4,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step283289 : Forces 13 101 13 [1,7,11,9,6,0,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194533 : Forces 13 101 12 [1,7,11,9,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283287⟩, True.intro⟩, True.intro⟩, step283288⟩, step283289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283290 : Forces 13 101 13 [1,7,0,9,6,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283291 : Forces 13 101 13 [1,7,12,9,6,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step283292 : Forces 13 101 13 [1,7,0,9,6,11,10,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283293 : Forces 13 101 13 [1,7,0,9,6,11,10,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194534 : Forces 13 101 12 [1,7,0,9,6,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283292⟩, step283293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194535 : Forces 13 101 12 [1,7,0,9,6,0,10,4,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step283294 : Forces 13 101 13 [1,7,0,9,6,0,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step449589 : Forces 13 101 18 [1,7,12,9,6,0,10,4,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step449590 : Forces 13 101 18 [1,7,12,9,6,17,10,4,0,11,2,3] [] Required := by
  refine collision 2 5 5 7 27 ?_
  decide +kernel

theorem step449591 : Forces 13 101 18 [1,7,12,9,6,0,10,4,17,11,2,3] [] Required := by
  refine collision 1 4 8 10 28 ?_
  decide +kernel

theorem step445777 : Forces 13 101 17 [1,7,12,9,6,0,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step449589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449590⟩, True.intro⟩, True.intro⟩, step449591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436004 : Forces 13 101 16 [1,7,12,9,6,0,10,4,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445777
  decide +kernel

theorem step412582 : Forces 13 101 15 [1,7,12,9,6,0,10,4,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step436004
  decide +kernel

theorem step365814 : Forces 13 101 14 [1,7,12,9,6,0,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412582
  decide +kernel

theorem step283295 : Forces 13 101 13 [1,7,12,9,6,0,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365814
  decide +kernel

theorem step283296 : Forces 13 101 13 [1,7,0,9,6,12,10,4,0,11,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step283297 : Forces 13 101 13 [1,7,0,9,6,0,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194536 : Forces 13 101 12 [1,7,0,9,6,0,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283295⟩, True.intro⟩, True.intro⟩, step283296⟩, True.intro⟩, True.intro⟩, step283297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121895 : Forces 13 101 11 [1,7,0,9,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194533⟩, True.intro⟩, True.intro⟩, step194534⟩, True.intro⟩, True.intro⟩, step194535⟩, step194536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194537 : Forces 13 101 12 [1,7,0,9,6,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step194538 : Forces 13 101 12 [1,7,11,9,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step283298 : Forces 13 101 13 [1,7,0,9,6,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283299 : Forces 13 101 13 [1,7,12,9,6,11,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283300 : Forces 13 101 13 [1,7,0,9,6,11,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283301 : Forces 13 101 13 [1,7,0,9,6,11,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194539 : Forces 13 101 12 [1,7,0,9,6,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283300⟩, True.intro⟩, True.intro⟩, step283301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194540 : Forces 13 101 12 [1,7,0,9,6,0,11,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step194541 : Forces 13 101 12 [1,7,0,9,6,0,0,4,10,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step121896 : Forces 13 101 11 [1,7,0,9,6,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194538⟩, True.intro⟩, True.intro⟩, step194539⟩, step194540⟩, True.intro⟩, True.intro⟩, step194541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121897 : Forces 13 101 11 [1,7,0,9,6,0,0,4,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66549 : Forces 13 101 10 [1,7,0,9,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121893⟩, True.intro⟩, True.intro⟩, step121894⟩, step121895⟩, True.intro⟩, step121896⟩, step121897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121898 : Forces 13 101 11 [1,7,0,0,6,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step194542 : Forces 13 101 12 [1,7,10,0,6,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194543 : Forces 13 101 12 [1,7,10,11,6,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194544 : Forces 13 101 12 [1,7,10,0,6,9,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194545 : Forces 13 101 12 [1,7,10,0,6,9,0,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step283302 : Forces 13 101 13 [1,7,10,0,6,9,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step283303 : Forces 13 101 13 [1,7,10,12,6,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283304 : Forces 13 101 13 [1,7,10,0,6,9,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283305 : Forces 13 101 13 [1,7,10,0,6,9,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194546 : Forces 13 101 12 [1,7,10,0,6,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283303⟩, True.intro⟩, True.intro⟩, step283304⟩, True.intro⟩, step283305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121899 : Forces 13 101 11 [1,7,10,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194543⟩, True.intro⟩, True.intro⟩, step194544⟩, True.intro⟩, step194545⟩, step194546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194547 : Forces 13 101 12 [1,7,0,10,6,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194548 : Forces 13 101 12 [1,7,11,10,6,9,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194549 : Forces 13 101 12 [1,7,0,10,6,9,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194550 : Forces 13 101 12 [1,7,0,10,6,9,0,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step194551 : Forces 13 101 12 [1,7,0,10,6,9,0,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121900 : Forces 13 101 11 [1,7,0,10,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194549⟩, True.intro⟩, step194550⟩, step194551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194552 : Forces 13 101 12 [1,7,0,0,6,9,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194553 : Forces 13 101 12 [1,7,11,0,6,9,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283306 : Forces 13 101 13 [1,7,0,11,6,9,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283307 : Forces 13 101 13 [1,7,12,11,6,9,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step283308 : Forces 13 101 13 [1,7,0,11,6,9,10,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283309 : Forces 13 101 13 [1,7,0,11,6,9,10,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194554 : Forces 13 101 12 [1,7,0,11,6,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283308⟩, step283309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194555 : Forces 13 101 12 [1,7,0,0,6,9,10,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step283310 : Forces 13 101 13 [1,7,0,0,6,9,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step283311 : Forces 13 101 13 [1,7,12,0,6,9,10,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step283312 : Forces 13 101 13 [1,7,0,12,6,9,10,4,0,11,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step283313 : Forces 13 101 13 [1,7,0,0,6,9,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194556 : Forces 13 101 12 [1,7,0,0,6,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283311⟩, step283312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121901 : Forces 13 101 11 [1,7,0,0,6,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194553⟩, step194554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194555⟩, step194556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194557 : Forces 13 101 12 [1,7,0,0,6,9,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283314 : Forces 13 101 13 [1,7,11,0,6,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283315 : Forces 13 101 13 [1,7,11,12,6,9,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step365815 : Forces 13 101 14 [1,7,11,0,6,9,12,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step365816 : Forces 13 101 14 [1,7,11,13,6,9,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step365817 : Forces 13 101 14 [1,7,11,0,6,9,12,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283316 : Forces 13 101 13 [1,7,11,0,6,9,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283317 : Forces 13 101 13 [1,7,11,0,6,9,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194558 : Forces 13 101 12 [1,7,11,0,6,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283315⟩, True.intro⟩, True.intro⟩, step283316⟩, True.intro⟩, True.intro⟩, step283317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283318 : Forces 13 101 13 [1,7,0,11,6,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283319 : Forces 13 101 13 [1,7,12,11,6,9,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step283320 : Forces 13 101 13 [1,7,0,11,6,9,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283321 : Forces 13 101 13 [1,7,0,11,6,9,0,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194559 : Forces 13 101 12 [1,7,0,11,6,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283320⟩, True.intro⟩, True.intro⟩, step283321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194560 : Forces 13 101 12 [1,7,0,0,6,9,11,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194561 : Forces 13 101 12 [1,7,0,0,6,9,0,4,10,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step121902 : Forces 13 101 11 [1,7,0,0,6,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194558⟩, step194559⟩, True.intro⟩, True.intro⟩, step194560⟩, True.intro⟩, True.intro⟩, step194561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121903 : Forces 13 101 11 [1,7,0,0,6,9,0,4,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66550 : Forces 13 101 10 [1,7,0,0,6,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121899⟩, step121900⟩, True.intro⟩, True.intro⟩, step121901⟩, True.intro⟩, step121902⟩, step121903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121904 : Forces 13 101 11 [1,7,0,0,6,0,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step194562 : Forces 13 101 12 [1,7,10,0,6,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step194563 : Forces 13 101 12 [1,7,10,11,6,0,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194564 : Forces 13 101 12 [1,7,10,0,6,11,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step283322 : Forces 13 101 13 [1,7,10,0,6,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283323 : Forces 13 101 13 [1,7,10,12,6,0,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283324 : Forces 13 101 13 [1,7,10,0,6,12,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283325 : Forces 13 101 13 [1,7,10,0,6,0,9,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194565 : Forces 13 101 12 [1,7,10,0,6,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283323⟩, True.intro⟩, step283324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194566 : Forces 13 101 12 [1,7,10,0,6,0,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121905 : Forces 13 101 11 [1,7,10,0,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194563⟩, True.intro⟩, step194564⟩, True.intro⟩, True.intro⟩, step194565⟩, step194566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194567 : Forces 13 101 12 [1,7,0,10,6,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step283326 : Forces 13 101 13 [1,7,11,10,6,0,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step283327 : Forces 13 101 13 [1,7,11,10,6,12,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step283328 : Forces 13 101 13 [1,7,11,10,6,0,9,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step436005 : Forces 13 101 16 [1,7,11,10,6,0,9,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436006 : Forces 13 101 16 [1,7,11,10,6,15,9,4,0,12,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step436007 : Forces 13 101 16 [1,7,11,10,6,0,9,4,15,12,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step412583 : Forces 13 101 15 [1,7,11,10,6,0,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436006⟩, True.intro⟩, True.intro⟩, step436007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365818 : Forces 13 101 14 [1,7,11,10,6,0,9,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412583
  decide +kernel

theorem step283329 : Forces 13 101 13 [1,7,11,10,6,0,9,4,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step365818
  decide +kernel

theorem step194568 : Forces 13 101 12 [1,7,11,10,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283327⟩, True.intro⟩, True.intro⟩, step283328⟩, step283329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283330 : Forces 13 101 13 [1,7,0,10,6,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283331 : Forces 13 101 13 [1,7,12,10,6,11,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step283332 : Forces 13 101 13 [1,7,0,10,6,11,9,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step283333 : Forces 13 101 13 [1,7,0,10,6,11,9,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194569 : Forces 13 101 12 [1,7,0,10,6,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283332⟩, step283333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283334 : Forces 13 101 13 [1,7,0,10,6,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step412584 : Forces 13 101 15 [1,7,12,10,6,0,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412585 : Forces 13 101 15 [1,7,12,10,6,14,9,4,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step412586 : Forces 13 101 15 [1,7,12,10,6,0,9,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365819 : Forces 13 101 14 [1,7,12,10,6,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283335 : Forces 13 101 13 [1,7,12,10,6,0,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365819
  decide +kernel

theorem step283336 : Forces 13 101 13 [1,7,0,10,6,12,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step283337 : Forces 13 101 13 [1,7,0,10,6,0,9,4,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step194570 : Forces 13 101 12 [1,7,0,10,6,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283335⟩, True.intro⟩, True.intro⟩, step283336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194571 : Forces 13 101 12 [1,7,0,10,6,0,9,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121906 : Forces 13 101 11 [1,7,0,10,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194568⟩, True.intro⟩, True.intro⟩, step194569⟩, True.intro⟩, True.intro⟩, step194570⟩, step194571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194572 : Forces 13 101 12 [1,7,0,0,6,10,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194573 : Forces 13 101 12 [1,7,11,0,6,10,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283338 : Forces 13 101 13 [1,7,0,11,6,10,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283339 : Forces 13 101 13 [1,7,12,11,6,10,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step283340 : Forces 13 101 13 [1,7,0,11,6,10,9,4,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step283341 : Forces 13 101 13 [1,7,0,11,6,10,9,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194574 : Forces 13 101 12 [1,7,0,11,6,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283340⟩, step283341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283342 : Forces 13 101 13 [1,7,0,0,6,10,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step283343 : Forces 13 101 13 [1,7,12,0,6,10,9,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step283344 : Forces 13 101 13 [1,7,0,12,6,10,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step283345 : Forces 13 101 13 [1,7,0,0,6,10,9,4,11,12,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step194575 : Forces 13 101 12 [1,7,0,0,6,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283343⟩, step283344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194576 : Forces 13 101 12 [1,7,0,0,6,10,9,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121907 : Forces 13 101 11 [1,7,0,0,6,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194573⟩, step194574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194575⟩, step194576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194577 : Forces 13 101 12 [1,7,0,0,6,0,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step283346 : Forces 13 101 13 [1,7,11,0,6,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283347 : Forces 13 101 13 [1,7,11,12,6,0,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step283348 : Forces 13 101 13 [1,7,11,0,6,12,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283349 : Forces 13 101 13 [1,7,11,0,6,0,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194578 : Forces 13 101 12 [1,7,11,0,6,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283347⟩, True.intro⟩, step283348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194579 : Forces 13 101 12 [1,7,0,11,6,0,9,4,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step194580 : Forces 13 101 12 [1,7,0,0,6,11,9,4,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step194581 : Forces 13 101 12 [1,7,0,0,6,0,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121908 : Forces 13 101 11 [1,7,0,0,6,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194578⟩, step194579⟩, True.intro⟩, step194580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194582 : Forces 13 101 12 [1,7,0,0,6,0,9,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step412587 : Forces 13 101 15 [1,7,11,0,6,0,9,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step445778 : Forces 13 101 17 [1,7,11,14,6,0,9,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445779 : Forces 13 101 17 [1,7,11,14,6,16,9,4,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step445780 : Forces 13 101 17 [1,7,11,14,6,0,9,4,16,10,2,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step436008 : Forces 13 101 16 [1,7,11,14,6,0,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445779⟩, True.intro⟩, True.intro⟩, step445780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412588 : Forces 13 101 15 [1,7,11,14,6,0,9,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436008
  decide +kernel

theorem step445781 : Forces 13 101 17 [1,7,11,0,6,14,9,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445782 : Forces 13 101 17 [1,7,11,16,6,14,9,4,0,10,2,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step445783 : Forces 13 101 17 [1,7,11,0,6,14,9,4,16,10,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step436009 : Forces 13 101 16 [1,7,11,0,6,14,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412589 : Forces 13 101 15 [1,7,11,0,6,14,9,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436009
  decide +kernel

theorem step412590 : Forces 13 101 15 [1,7,11,0,6,0,9,4,14,10,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step365820 : Forces 13 101 14 [1,7,11,0,6,0,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412588⟩, True.intro⟩, step412589⟩, True.intro⟩, True.intro⟩, step412590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283350 : Forces 13 101 13 [1,7,11,0,6,0,9,4,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step365820
  decide +kernel

theorem step194583 : Forces 13 101 12 [1,7,11,0,6,0,9,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283350
  decide +kernel

theorem step194584 : Forces 13 101 12 [1,7,0,11,6,0,9,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step194585 : Forces 13 101 12 [1,7,0,0,6,11,9,4,0,10,2,3] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step194586 : Forces 13 101 12 [1,7,0,0,6,0,9,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121909 : Forces 13 101 11 [1,7,0,0,6,0,9,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194583⟩, step194584⟩, True.intro⟩, step194585⟩, True.intro⟩, True.intro⟩, step194586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66551 : Forces 13 101 10 [1,7,0,0,6,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121905⟩, step121906⟩, True.intro⟩, step121907⟩, True.intro⟩, True.intro⟩, step121908⟩, step121909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121910 : Forces 13 101 11 [1,7,0,0,6,0,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step194587 : Forces 13 101 12 [1,7,10,0,6,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step194588 : Forces 13 101 12 [1,7,10,11,6,0,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194589 : Forces 13 101 12 [1,7,10,0,6,11,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step283351 : Forces 13 101 13 [1,7,10,0,6,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283352 : Forces 13 101 13 [1,7,10,12,6,0,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283353 : Forces 13 101 13 [1,7,10,0,6,12,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283354 : Forces 13 101 13 [1,7,10,0,6,0,11,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194590 : Forces 13 101 12 [1,7,10,0,6,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283352⟩, True.intro⟩, step283353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194591 : Forces 13 101 12 [1,7,10,0,6,0,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121911 : Forces 13 101 11 [1,7,10,0,6,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194588⟩, True.intro⟩, step194589⟩, step194590⟩, True.intro⟩, True.intro⟩, step194591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194592 : Forces 13 101 12 [1,7,0,10,6,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step283355 : Forces 13 101 13 [1,7,11,10,6,0,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step283356 : Forces 13 101 13 [1,7,11,10,6,12,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283357 : Forces 13 101 13 [1,7,11,10,6,0,12,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283358 : Forces 13 101 13 [1,7,11,10,6,0,0,4,9,12,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step194593 : Forces 13 101 12 [1,7,11,10,6,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283356⟩, step283357⟩, True.intro⟩, True.intro⟩, step283358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283359 : Forces 13 101 13 [1,7,0,10,6,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283360 : Forces 13 101 13 [1,7,12,10,6,11,0,4,9,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283361 : Forces 13 101 13 [1,7,0,10,6,11,12,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283362 : Forces 13 101 13 [1,7,0,10,6,11,0,4,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194594 : Forces 13 101 12 [1,7,0,10,6,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283361⟩, True.intro⟩, True.intro⟩, step283362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283363 : Forces 13 101 13 [1,7,0,10,6,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step412591 : Forces 13 101 15 [1,7,12,10,6,0,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412592 : Forces 13 101 15 [1,7,12,10,6,14,11,4,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step412593 : Forces 13 101 15 [1,7,12,10,6,0,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365821 : Forces 13 101 14 [1,7,12,10,6,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283364 : Forces 13 101 13 [1,7,12,10,6,0,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365821
  decide +kernel

theorem step283365 : Forces 13 101 13 [1,7,0,10,6,12,11,4,9,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step283366 : Forces 13 101 13 [1,7,0,10,6,0,11,4,9,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step194595 : Forces 13 101 12 [1,7,0,10,6,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283364⟩, True.intro⟩, True.intro⟩, step283365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194596 : Forces 13 101 12 [1,7,0,10,6,0,0,4,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121912 : Forces 13 101 11 [1,7,0,10,6,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194593⟩, True.intro⟩, True.intro⟩, step194594⟩, step194595⟩, True.intro⟩, True.intro⟩, step194596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194597 : Forces 13 101 12 [1,7,0,0,6,10,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283367 : Forces 13 101 13 [1,7,11,0,6,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283368 : Forces 13 101 13 [1,7,11,12,6,10,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283369 : Forces 13 101 13 [1,7,11,0,6,10,12,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283370 : Forces 13 101 13 [1,7,11,0,6,10,0,4,9,12,2,3] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step194598 : Forces 13 101 12 [1,7,11,0,6,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283368⟩, True.intro⟩, True.intro⟩, step283369⟩, True.intro⟩, True.intro⟩, step283370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283371 : Forces 13 101 13 [1,7,0,11,6,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283372 : Forces 13 101 13 [1,7,12,11,6,10,0,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step283373 : Forces 13 101 13 [1,7,0,11,6,10,12,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283374 : Forces 13 101 13 [1,7,0,11,6,10,0,4,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194599 : Forces 13 101 12 [1,7,0,11,6,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283373⟩, True.intro⟩, True.intro⟩, step283374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283375 : Forces 13 101 13 [1,7,0,0,6,10,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step412594 : Forces 13 101 15 [1,7,12,0,6,10,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412595 : Forces 13 101 15 [1,7,12,14,6,10,11,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step412596 : Forces 13 101 15 [1,7,12,0,6,10,11,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365822 : Forces 13 101 14 [1,7,12,0,6,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283376 : Forces 13 101 13 [1,7,12,0,6,10,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365822
  decide +kernel

theorem step283377 : Forces 13 101 13 [1,7,0,12,6,10,11,4,9,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step283378 : Forces 13 101 13 [1,7,0,0,6,10,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step194600 : Forces 13 101 12 [1,7,0,0,6,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283376⟩, step283377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194601 : Forces 13 101 12 [1,7,0,0,6,10,0,4,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121913 : Forces 13 101 11 [1,7,0,0,6,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194598⟩, step194599⟩, True.intro⟩, True.intro⟩, step194600⟩, True.intro⟩, True.intro⟩, step194601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194602 : Forces 13 101 12 [1,7,0,0,6,0,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step283379 : Forces 13 101 13 [1,7,11,0,6,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step283380 : Forces 13 101 13 [1,7,11,12,6,0,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step283381 : Forces 13 101 13 [1,7,11,0,6,12,10,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283382 : Forces 13 101 13 [1,7,11,0,6,0,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194603 : Forces 13 101 12 [1,7,11,0,6,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283380⟩, True.intro⟩, step283381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194604 : Forces 13 101 12 [1,7,0,11,6,0,10,4,9,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step194605 : Forces 13 101 12 [1,7,0,0,6,11,10,4,9,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step194606 : Forces 13 101 12 [1,7,0,0,6,0,10,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121914 : Forces 13 101 11 [1,7,0,0,6,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194603⟩, step194604⟩, True.intro⟩, step194605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121915 : Forces 13 101 11 [1,7,0,0,6,0,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step66552 : Forces 13 101 10 [1,7,0,0,6,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121911⟩, step121912⟩, True.intro⟩, step121913⟩, step121914⟩, True.intro⟩, True.intro⟩, step121915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121916 : Forces 13 101 11 [1,7,0,0,6,0,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step121917 : Forces 13 101 11 [1,7,10,0,6,0,0,4,0,9,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step283383 : Forces 13 101 13 [1,7,0,10,6,0,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step283384 : Forces 13 101 13 [1,7,12,10,6,0,0,4,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step365823 : Forces 13 101 14 [1,7,0,10,6,12,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step436010 : Forces 13 101 16 [1,7,13,10,6,12,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436011 : Forces 13 101 16 [1,7,13,10,6,12,15,4,0,9,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step436012 : Forces 13 101 16 [1,7,13,10,6,12,0,4,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step412597 : Forces 13 101 15 [1,7,13,10,6,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436011⟩, True.intro⟩, step436012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365824 : Forces 13 101 14 [1,7,13,10,6,12,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412597
  decide +kernel

theorem step365825 : Forces 13 101 14 [1,7,0,10,6,12,13,4,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step365826 : Forces 13 101 14 [1,7,0,10,6,12,0,4,13,9,2,3] [] Required := by
  refine collision 3 6 7 11 28 ?_
  decide +kernel

theorem step283385 : Forces 13 101 13 [1,7,0,10,6,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365825⟩, True.intro⟩, step365826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283386 : Forces 13 101 13 [1,7,0,10,6,0,12,4,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step283387 : Forces 13 101 13 [1,7,0,10,6,0,0,4,12,9,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step194607 : Forces 13 101 12 [1,7,0,10,6,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283384⟩, True.intro⟩, True.intro⟩, step283385⟩, step283386⟩, True.intro⟩, step283387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121918 : Forces 13 101 11 [1,7,0,10,6,0,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194607
  decide +kernel

theorem step283388 : Forces 13 101 13 [1,7,0,0,6,10,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step365827 : Forces 13 101 14 [1,7,12,0,6,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step365828 : Forces 13 101 14 [1,7,12,13,6,10,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step436013 : Forces 13 101 16 [1,7,12,0,6,10,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step436014 : Forces 13 101 16 [1,7,12,15,6,10,13,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step436015 : Forces 13 101 16 [1,7,12,0,6,10,13,4,15,9,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step412598 : Forces 13 101 15 [1,7,12,0,6,10,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365829 : Forces 13 101 14 [1,7,12,0,6,10,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412598
  decide +kernel

theorem step365830 : Forces 13 101 14 [1,7,12,0,6,10,0,4,13,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x839c2908)] ?_
  decide +kernel

theorem step283389 : Forces 13 101 13 [1,7,12,0,6,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365828⟩, True.intro⟩, True.intro⟩, step365829⟩, True.intro⟩, step365830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365831 : Forces 13 101 14 [1,7,0,12,6,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step436016 : Forces 13 101 16 [1,7,13,12,6,10,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436017 : Forces 13 101 16 [1,7,13,12,6,10,15,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step436018 : Forces 13 101 16 [1,7,13,12,6,10,0,4,15,9,2,3] [] Required := by
  refine collision 0 4 7 12 33 ?_
  decide +kernel

theorem step412599 : Forces 13 101 15 [1,7,13,12,6,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step436016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436017⟩, True.intro⟩, step436018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365832 : Forces 13 101 14 [1,7,13,12,6,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412599
  decide +kernel

theorem step365833 : Forces 13 101 14 [1,7,0,12,6,10,13,4,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step365834 : Forces 13 101 14 [1,7,0,12,6,10,0,4,13,9,2,3] [] Required := by
  refine collision 3 6 7 11 28 ?_
  decide +kernel

theorem step283390 : Forces 13 101 13 [1,7,0,12,6,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365833⟩, True.intro⟩, step365834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283391 : Forces 13 101 13 [1,7,0,0,6,10,12,4,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283392 : Forces 13 101 13 [1,7,0,0,6,10,0,4,12,9,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step194608 : Forces 13 101 12 [1,7,0,0,6,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step283388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283389⟩, step283390⟩, True.intro⟩, True.intro⟩, step283391⟩, True.intro⟩, step283392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121919 : Forces 13 101 11 [1,7,0,0,6,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194608
  decide +kernel

theorem step121920 : Forces 13 101 11 [1,7,0,0,6,0,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121921 : Forces 13 101 11 [1,7,0,0,6,0,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66553 : Forces 13 101 10 [1,7,0,0,6,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121917⟩, step121918⟩, True.intro⟩, step121919⟩, step121920⟩, True.intro⟩, step121921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
