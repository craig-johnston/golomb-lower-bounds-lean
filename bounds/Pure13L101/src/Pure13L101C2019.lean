import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97025 : Forces 13 101 10 [3,1,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97026 : Forces 13 101 10 [3,1,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step162510 : Forces 13 101 11 [3,1,0,8,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step162511 : Forces 13 101 11 [3,1,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step248536 : Forces 13 101 12 [3,1,0,8,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248537 : Forces 13 101 12 [3,1,11,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step248538 : Forces 13 101 12 [3,1,0,8,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step248539 : Forces 13 101 12 [3,1,0,8,9,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step345461 : Forces 13 101 13 [3,1,0,8,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345462 : Forces 13 101 13 [3,1,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345463 : Forces 13 101 13 [3,1,0,8,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step345464 : Forces 13 101 13 [3,1,0,8,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248540 : Forces 13 101 12 [3,1,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345463⟩, True.intro⟩, step345464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162512 : Forces 13 101 11 [3,1,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248538⟩, True.intro⟩, step248539⟩, step248540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248541 : Forces 13 101 12 [3,1,0,8,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248542 : Forces 13 101 12 [3,1,11,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step345465 : Forces 13 101 13 [3,1,0,8,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345466 : Forces 13 101 13 [3,1,12,8,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345467 : Forces 13 101 13 [3,1,0,8,9,11,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345468 : Forces 13 101 13 [3,1,0,8,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248543 : Forces 13 101 12 [3,1,0,8,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345467⟩, step345468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248544 : Forces 13 101 12 [3,1,0,8,9,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248545 : Forces 13 101 12 [3,1,0,8,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162513 : Forces 13 101 11 [3,1,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248542⟩, True.intro⟩, True.intro⟩, step248543⟩, True.intro⟩, True.intro⟩, step248544⟩, step248545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248546 : Forces 13 101 12 [3,1,0,8,9,0,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248547 : Forces 13 101 12 [3,1,11,8,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step345469 : Forces 13 101 13 [3,1,0,8,9,11,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345470 : Forces 13 101 13 [3,1,12,8,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345471 : Forces 13 101 13 [3,1,0,8,9,11,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345472 : Forces 13 101 13 [3,1,0,8,9,11,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248548 : Forces 13 101 12 [3,1,0,8,9,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345471⟩, True.intro⟩, True.intro⟩, step345472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248549 : Forces 13 101 12 [3,1,0,8,9,0,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step248550 : Forces 13 101 12 [3,1,0,8,9,0,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162514 : Forces 13 101 11 [3,1,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248547⟩, True.intro⟩, True.intro⟩, step248548⟩, step248549⟩, True.intro⟩, True.intro⟩, step248550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162515 : Forces 13 101 11 [3,1,0,8,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step97027 : Forces 13 101 10 [3,1,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162511⟩, True.intro⟩, True.intro⟩, step162512⟩, step162513⟩, True.intro⟩, step162514⟩, step162515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162516 : Forces 13 101 11 [3,1,0,8,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162517 : Forces 13 101 11 [3,1,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step248551 : Forces 13 101 12 [3,1,0,8,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248552 : Forces 13 101 12 [3,1,11,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step345473 : Forces 13 101 13 [3,1,0,8,10,9,11,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345474 : Forces 13 101 13 [3,1,12,8,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step345475 : Forces 13 101 13 [3,1,0,8,10,9,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step345476 : Forces 13 101 13 [3,1,0,8,10,9,11,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248553 : Forces 13 101 12 [3,1,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345475⟩, step345476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345477 : Forces 13 101 13 [3,1,0,8,10,9,0,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345478 : Forces 13 101 13 [3,1,12,8,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step345479 : Forces 13 101 13 [3,1,0,8,10,9,12,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345480 : Forces 13 101 13 [3,1,0,8,10,9,0,6,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248554 : Forces 13 101 12 [3,1,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345479⟩, True.intro⟩, True.intro⟩, step345480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248555 : Forces 13 101 12 [3,1,0,8,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162518 : Forces 13 101 11 [3,1,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248553⟩, True.intro⟩, step248554⟩, step248555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248556 : Forces 13 101 12 [3,1,0,8,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248557 : Forces 13 101 12 [3,1,11,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step248558 : Forces 13 101 12 [3,1,0,8,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345481 : Forces 13 101 13 [3,1,0,8,0,9,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345482 : Forces 13 101 13 [3,1,12,8,0,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402173 : Forces 13 101 14 [3,1,0,8,12,9,10,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402174 : Forces 13 101 14 [3,1,13,8,12,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402175 : Forces 13 101 14 [3,1,0,8,12,9,10,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345483 : Forces 13 101 13 [3,1,0,8,12,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345484 : Forces 13 101 13 [3,1,0,8,0,9,10,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248559 : Forces 13 101 12 [3,1,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345482⟩, True.intro⟩, step345483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248560 : Forces 13 101 12 [3,1,0,8,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162519 : Forces 13 101 11 [3,1,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248557⟩, True.intro⟩, step248558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248559⟩, step248560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248561 : Forces 13 101 12 [3,1,0,8,0,9,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248562 : Forces 13 101 12 [3,1,11,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step345485 : Forces 13 101 13 [3,1,0,8,11,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345486 : Forces 13 101 13 [3,1,12,8,11,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345487 : Forces 13 101 13 [3,1,0,8,11,9,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345488 : Forces 13 101 13 [3,1,0,8,11,9,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248563 : Forces 13 101 12 [3,1,0,8,11,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345487⟩, True.intro⟩, True.intro⟩, step345488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345489 : Forces 13 101 13 [3,1,0,8,0,9,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345490 : Forces 13 101 13 [3,1,12,8,0,9,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345491 : Forces 13 101 13 [3,1,0,8,12,9,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345492 : Forces 13 101 13 [3,1,0,8,0,9,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248564 : Forces 13 101 12 [3,1,0,8,0,9,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345490⟩, True.intro⟩, step345491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248565 : Forces 13 101 12 [3,1,0,8,0,9,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162520 : Forces 13 101 11 [3,1,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248562⟩, True.intro⟩, step248563⟩, True.intro⟩, step248564⟩, True.intro⟩, True.intro⟩, step248565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248566 : Forces 13 101 12 [3,1,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248567 : Forces 13 101 12 [3,1,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345493 : Forces 13 101 13 [3,1,0,8,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345494 : Forces 13 101 13 [3,1,12,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step402176 : Forces 13 101 14 [3,1,0,8,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402177 : Forces 13 101 14 [3,1,13,8,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402178 : Forces 13 101 14 [3,1,0,8,11,9,12,6,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step345495 : Forces 13 101 13 [3,1,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step402176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345496 : Forces 13 101 13 [3,1,0,8,11,9,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step248568 : Forces 13 101 12 [3,1,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step345493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345495⟩, True.intro⟩, step345496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248569 : Forces 13 101 12 [3,1,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step248570 : Forces 13 101 12 [3,1,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162521 : Forces 13 101 11 [3,1,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step248566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248567⟩, True.intro⟩, step248568⟩, True.intro⟩, step248569⟩, True.intro⟩, step248570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97028 : Forces 13 101 10 [3,1,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162517⟩, True.intro⟩, step162518⟩, True.intro⟩, step162519⟩, True.intro⟩, step162520⟩, step162521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162522 : Forces 13 101 11 [3,1,0,8,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162523 : Forces 13 101 11 [3,1,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step248571 : Forces 13 101 12 [3,1,0,8,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248572 : Forces 13 101 12 [3,1,11,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345497 : Forces 13 101 13 [3,1,0,8,10,11,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345498 : Forces 13 101 13 [3,1,12,8,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step345499 : Forces 13 101 13 [3,1,0,8,10,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step402179 : Forces 13 101 14 [3,1,0,8,10,11,9,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402180 : Forces 13 101 14 [3,1,13,8,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402181 : Forces 13 101 14 [3,1,0,8,10,11,9,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step345500 : Forces 13 101 13 [3,1,0,8,10,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step402179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248573 : Forces 13 101 12 [3,1,0,8,10,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345499⟩, step345500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345501 : Forces 13 101 13 [3,1,0,8,10,0,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step431325 : Forces 13 101 15 [3,1,12,8,10,0,9,6,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step431326 : Forces 13 101 15 [3,1,12,8,10,14,9,6,11,0,5,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step431327 : Forces 13 101 15 [3,1,12,8,10,0,9,6,11,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step402182 : Forces 13 101 14 [3,1,12,8,10,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step431325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345502 : Forces 13 101 13 [3,1,12,8,10,0,9,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402182
  decide +kernel

theorem step402183 : Forces 13 101 14 [3,1,0,8,10,12,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402184 : Forces 13 101 14 [3,1,13,8,10,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402185 : Forces 13 101 14 [3,1,0,8,10,12,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step345503 : Forces 13 101 13 [3,1,0,8,10,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345504 : Forces 13 101 13 [3,1,0,8,10,0,9,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248574 : Forces 13 101 12 [3,1,0,8,10,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345502⟩, True.intro⟩, True.intro⟩, step345503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248575 : Forces 13 101 12 [3,1,0,8,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162524 : Forces 13 101 11 [3,1,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248572⟩, True.intro⟩, True.intro⟩, step248573⟩, True.intro⟩, True.intro⟩, step248574⟩, step248575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248576 : Forces 13 101 12 [3,1,0,8,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248577 : Forces 13 101 12 [3,1,11,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step248578 : Forces 13 101 12 [3,1,0,8,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345505 : Forces 13 101 13 [3,1,0,8,0,10,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345506 : Forces 13 101 13 [3,1,12,8,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step402186 : Forces 13 101 14 [3,1,0,8,12,10,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402187 : Forces 13 101 14 [3,1,13,8,12,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402188 : Forces 13 101 14 [3,1,0,8,12,10,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345507 : Forces 13 101 13 [3,1,0,8,12,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345508 : Forces 13 101 13 [3,1,0,8,0,10,9,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248579 : Forces 13 101 12 [3,1,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345506⟩, True.intro⟩, step345507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345509 : Forces 13 101 13 [3,1,0,8,0,10,9,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345510 : Forces 13 101 13 [3,1,12,8,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402189 : Forces 13 101 14 [3,1,0,8,12,10,9,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402190 : Forces 13 101 14 [3,1,13,8,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step402191 : Forces 13 101 14 [3,1,0,8,12,10,9,6,13,11,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step345511 : Forces 13 101 13 [3,1,0,8,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step402189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345512 : Forces 13 101 13 [3,1,0,8,0,10,9,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step248580 : Forces 13 101 12 [3,1,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step345509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345510⟩, True.intro⟩, step345511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162525 : Forces 13 101 11 [3,1,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248577⟩, True.intro⟩, step248578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248579⟩, step248580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248581 : Forces 13 101 12 [3,1,0,8,0,0,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248582 : Forces 13 101 12 [3,1,11,8,0,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345513 : Forces 13 101 13 [3,1,0,8,11,0,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345514 : Forces 13 101 13 [3,1,12,8,11,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402192 : Forces 13 101 14 [3,1,0,8,11,12,9,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402193 : Forces 13 101 14 [3,1,13,8,11,12,9,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402194 : Forces 13 101 14 [3,1,0,8,11,12,9,6,10,13,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step345515 : Forces 13 101 13 [3,1,0,8,11,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345516 : Forces 13 101 13 [3,1,0,8,11,0,9,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248583 : Forces 13 101 12 [3,1,0,8,11,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345514⟩, True.intro⟩, True.intro⟩, step345515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345517 : Forces 13 101 13 [3,1,0,8,0,11,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345518 : Forces 13 101 13 [3,1,12,8,0,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345519 : Forces 13 101 13 [3,1,0,8,12,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345520 : Forces 13 101 13 [3,1,0,8,0,11,9,6,10,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step248584 : Forces 13 101 12 [3,1,0,8,0,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345518⟩, True.intro⟩, step345519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248585 : Forces 13 101 12 [3,1,0,8,0,0,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162526 : Forces 13 101 11 [3,1,0,8,0,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248582⟩, True.intro⟩, step248583⟩, step248584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162527 : Forces 13 101 11 [3,1,0,8,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97029 : Forces 13 101 10 [3,1,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162523⟩, True.intro⟩, step162524⟩, step162525⟩, True.intro⟩, True.intro⟩, step162526⟩, step162527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162528 : Forces 13 101 11 [3,1,0,8,0,0,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step162529 : Forces 13 101 11 [3,1,10,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a41344d18a40a51852882942),(1818,p 0xa52889a294a),(1818,p 0x79a294a),(1819,p 0x318c)] ?_
  decide +kernel

theorem step248586 : Forces 13 101 12 [3,1,0,8,10,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248587 : Forces 13 101 12 [3,1,11,8,10,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345521 : Forces 13 101 13 [3,1,0,8,10,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345522 : Forces 13 101 13 [3,1,12,8,10,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step345523 : Forces 13 101 13 [3,1,0,8,10,11,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345524 : Forces 13 101 13 [3,1,0,8,10,11,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step248588 : Forces 13 101 12 [3,1,0,8,10,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345523⟩, True.intro⟩, True.intro⟩, step345524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345525 : Forces 13 101 13 [3,1,0,8,10,0,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step431328 : Forces 13 101 15 [3,1,12,8,10,0,11,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step431329 : Forces 13 101 15 [3,1,12,8,10,14,11,6,9,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step431330 : Forces 13 101 15 [3,1,12,8,10,0,11,6,9,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step402195 : Forces 13 101 14 [3,1,12,8,10,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345526 : Forces 13 101 13 [3,1,12,8,10,0,11,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402195
  decide +kernel

theorem step402196 : Forces 13 101 14 [3,1,0,8,10,12,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402197 : Forces 13 101 14 [3,1,13,8,10,12,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402198 : Forces 13 101 14 [3,1,0,8,10,12,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step345527 : Forces 13 101 13 [3,1,0,8,10,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345528 : Forces 13 101 13 [3,1,0,8,10,0,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248589 : Forces 13 101 12 [3,1,0,8,10,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345526⟩, True.intro⟩, True.intro⟩, step345527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248590 : Forces 13 101 12 [3,1,0,8,10,0,0,6,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162530 : Forces 13 101 11 [3,1,0,8,10,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248587⟩, True.intro⟩, True.intro⟩, step248588⟩, step248589⟩, True.intro⟩, True.intro⟩, step248590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248591 : Forces 13 101 12 [3,1,0,8,0,10,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248592 : Forces 13 101 12 [3,1,11,8,0,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345529 : Forces 13 101 13 [3,1,0,8,11,10,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345530 : Forces 13 101 13 [3,1,12,8,11,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step402199 : Forces 13 101 14 [3,1,0,8,11,10,12,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402200 : Forces 13 101 14 [3,1,13,8,11,10,12,6,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step402201 : Forces 13 101 14 [3,1,0,8,11,10,12,6,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step345531 : Forces 13 101 13 [3,1,0,8,11,10,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345532 : Forces 13 101 13 [3,1,0,8,11,10,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248593 : Forces 13 101 12 [3,1,0,8,11,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345531⟩, True.intro⟩, True.intro⟩, step345532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345533 : Forces 13 101 13 [3,1,0,8,0,10,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345534 : Forces 13 101 13 [3,1,12,8,0,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step402202 : Forces 13 101 14 [3,1,0,8,12,10,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402203 : Forces 13 101 14 [3,1,13,8,12,10,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402204 : Forces 13 101 14 [3,1,0,8,12,10,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345535 : Forces 13 101 13 [3,1,0,8,12,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345536 : Forces 13 101 13 [3,1,0,8,0,10,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248594 : Forces 13 101 12 [3,1,0,8,0,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345534⟩, True.intro⟩, step345535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248595 : Forces 13 101 12 [3,1,0,8,0,10,0,6,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162531 : Forces 13 101 11 [3,1,0,8,0,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248592⟩, True.intro⟩, step248593⟩, True.intro⟩, step248594⟩, True.intro⟩, True.intro⟩, step248595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248596 : Forces 13 101 12 [3,1,0,8,0,0,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step248597 : Forces 13 101 12 [3,1,11,8,0,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345537 : Forces 13 101 13 [3,1,0,8,11,0,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345538 : Forces 13 101 13 [3,1,12,8,11,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402205 : Forces 13 101 14 [3,1,0,8,11,12,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402206 : Forces 13 101 14 [3,1,13,8,11,12,10,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402207 : Forces 13 101 14 [3,1,0,8,11,12,10,6,9,13,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step345539 : Forces 13 101 13 [3,1,0,8,11,12,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345540 : Forces 13 101 13 [3,1,0,8,11,0,10,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248598 : Forces 13 101 12 [3,1,0,8,11,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345538⟩, True.intro⟩, True.intro⟩, step345539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345541 : Forces 13 101 13 [3,1,0,8,0,11,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345542 : Forces 13 101 13 [3,1,12,8,0,11,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402208 : Forces 13 101 14 [3,1,0,8,12,11,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402209 : Forces 13 101 14 [3,1,13,8,12,11,10,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step402210 : Forces 13 101 14 [3,1,0,8,12,11,10,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345543 : Forces 13 101 13 [3,1,0,8,12,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345544 : Forces 13 101 13 [3,1,0,8,0,11,10,6,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step248599 : Forces 13 101 12 [3,1,0,8,0,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345542⟩, True.intro⟩, step345543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248600 : Forces 13 101 12 [3,1,0,8,0,0,10,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162532 : Forces 13 101 11 [3,1,0,8,0,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248597⟩, True.intro⟩, step248598⟩, step248599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162533 : Forces 13 101 11 [3,1,0,8,0,0,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97030 : Forces 13 101 10 [3,1,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step162528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162529⟩, True.intro⟩, step162530⟩, step162531⟩, step162532⟩, True.intro⟩, True.intro⟩, step162533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162534 : Forces 13 101 11 [3,1,0,8,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162535 : Forces 13 101 11 [3,1,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248601 : Forces 13 101 12 [3,1,0,8,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step248602 : Forces 13 101 12 [3,1,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step345545 : Forces 13 101 13 [3,1,0,8,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345546 : Forces 13 101 13 [3,1,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345547 : Forces 13 101 13 [3,1,0,8,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345548 : Forces 13 101 13 [3,1,0,8,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step248603 : Forces 13 101 12 [3,1,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345547⟩, True.intro⟩, step345548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345549 : Forces 13 101 13 [3,1,0,8,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345550 : Forces 13 101 13 [3,1,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402211 : Forces 13 101 14 [3,1,0,8,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402212 : Forces 13 101 14 [3,1,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402213 : Forces 13 101 14 [3,1,0,8,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step345551 : Forces 13 101 13 [3,1,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345552 : Forces 13 101 13 [3,1,0,8,10,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step248604 : Forces 13 101 12 [3,1,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345550⟩, True.intro⟩, True.intro⟩, step345551⟩, True.intro⟩, True.intro⟩, step345552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248605 : Forces 13 101 12 [3,1,0,8,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step162536 : Forces 13 101 11 [3,1,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248602⟩, True.intro⟩, True.intro⟩, step248603⟩, step248604⟩, True.intro⟩, step248605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248606 : Forces 13 101 12 [3,1,0,8,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248607 : Forces 13 101 12 [3,1,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step345553 : Forces 13 101 13 [3,1,0,8,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345554 : Forces 13 101 13 [3,1,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402214 : Forces 13 101 14 [3,1,0,8,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402215 : Forces 13 101 14 [3,1,13,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402216 : Forces 13 101 14 [3,1,0,8,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step345555 : Forces 13 101 13 [3,1,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345556 : Forces 13 101 13 [3,1,0,8,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step248608 : Forces 13 101 12 [3,1,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345555⟩, True.intro⟩, step345556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345557 : Forces 13 101 13 [3,1,0,8,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345558 : Forces 13 101 13 [3,1,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402217 : Forces 13 101 14 [3,1,0,8,12,10,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402218 : Forces 13 101 14 [3,1,13,8,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402219 : Forces 13 101 14 [3,1,0,8,12,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step345559 : Forces 13 101 13 [3,1,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345560 : Forces 13 101 13 [3,1,0,8,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step248609 : Forces 13 101 12 [3,1,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345558⟩, True.intro⟩, step345559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248610 : Forces 13 101 12 [3,1,0,8,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162537 : Forces 13 101 11 [3,1,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248607⟩, True.intro⟩, step248608⟩, True.intro⟩, step248609⟩, True.intro⟩, step248610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162538 : Forces 13 101 11 [3,1,0,8,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step162539 : Forces 13 101 11 [3,1,0,8,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step97031 : Forces 13 101 10 [3,1,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step162534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162535⟩, True.intro⟩, step162536⟩, step162537⟩, step162538⟩, True.intro⟩, step162539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47225 : Forces 13 101 9 [3,1,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step97025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97026⟩, True.intro⟩, step97027⟩, step97028⟩, step97029⟩, True.intro⟩, step97030⟩, step97031⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
