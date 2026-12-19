import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43182 : Forces 13 101 9 [1,0,0,7,0,6,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step152733 : Forces 13 101 11 [1,8,0,7,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233484 : Forces 13 101 12 [1,8,10,7,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233485 : Forces 13 101 12 [1,8,10,7,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step233486 : Forces 13 101 12 [1,8,10,7,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step328478 : Forces 13 101 13 [1,8,10,7,0,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328479 : Forces 13 101 13 [1,8,10,7,12,6,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328480 : Forces 13 101 13 [1,8,10,7,0,6,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328481 : Forces 13 101 13 [1,8,10,7,0,6,0,4,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233487 : Forces 13 101 12 [1,8,10,7,0,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328479⟩, True.intro⟩, step328480⟩, True.intro⟩, True.intro⟩, step328481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328482 : Forces 13 101 13 [1,8,10,7,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step328483 : Forces 13 101 13 [1,8,10,7,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328484 : Forces 13 101 13 [1,8,10,7,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328485 : Forces 13 101 13 [1,8,10,7,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233488 : Forces 13 101 12 [1,8,10,7,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328483⟩, True.intro⟩, step328484⟩, True.intro⟩, step328485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152734 : Forces 13 101 11 [1,8,10,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233485⟩, True.intro⟩, step233486⟩, True.intro⟩, step233487⟩, step233488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233489 : Forces 13 101 12 [1,8,0,7,10,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233490 : Forces 13 101 12 [1,8,11,7,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step233491 : Forces 13 101 12 [1,8,0,7,10,6,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step328486 : Forces 13 101 13 [1,8,0,7,10,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328487 : Forces 13 101 13 [1,8,12,7,10,6,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328488 : Forces 13 101 13 [1,8,0,7,10,6,12,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328489 : Forces 13 101 13 [1,8,0,7,10,6,0,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233492 : Forces 13 101 12 [1,8,0,7,10,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328488⟩, True.intro⟩, True.intro⟩, step328489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233493 : Forces 13 101 12 [1,8,0,7,10,6,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152735 : Forces 13 101 11 [1,8,0,7,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233491⟩, True.intro⟩, step233492⟩, step233493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233494 : Forces 13 101 12 [1,8,0,7,0,6,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step233495 : Forces 13 101 12 [1,8,11,7,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step328490 : Forces 13 101 13 [1,8,0,7,11,6,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328491 : Forces 13 101 13 [1,8,12,7,11,6,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step328492 : Forces 13 101 13 [1,8,0,7,11,6,10,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step328493 : Forces 13 101 13 [1,8,0,7,11,6,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233496 : Forces 13 101 12 [1,8,0,7,11,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328492⟩, step328493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328494 : Forces 13 101 13 [1,8,0,7,0,6,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328495 : Forces 13 101 13 [1,8,12,7,0,6,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step328496 : Forces 13 101 13 [1,8,0,7,12,6,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328497 : Forces 13 101 13 [1,8,0,7,0,6,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233497 : Forces 13 101 12 [1,8,0,7,0,6,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328495⟩, True.intro⟩, step328496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233498 : Forces 13 101 12 [1,8,0,7,0,6,10,4,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152736 : Forces 13 101 11 [1,8,0,7,0,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233495⟩, True.intro⟩, step233496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233497⟩, step233498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233499 : Forces 13 101 12 [1,8,0,7,0,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step328498 : Forces 13 101 13 [1,8,11,7,0,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328499 : Forces 13 101 13 [1,8,11,7,12,6,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step328500 : Forces 13 101 13 [1,8,11,7,0,6,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step328501 : Forces 13 101 13 [1,8,11,7,0,6,0,4,10,12,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step233500 : Forces 13 101 12 [1,8,11,7,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328499⟩, True.intro⟩, step328500⟩, True.intro⟩, True.intro⟩, step328501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328502 : Forces 13 101 13 [1,8,0,7,11,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328503 : Forces 13 101 13 [1,8,12,7,11,6,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328504 : Forces 13 101 13 [1,8,0,7,11,6,12,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step328505 : Forces 13 101 13 [1,8,0,7,11,6,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233501 : Forces 13 101 12 [1,8,0,7,11,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328504⟩, True.intro⟩, True.intro⟩, step328505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328506 : Forces 13 101 13 [1,8,0,7,0,6,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step328507 : Forces 13 101 13 [1,8,12,7,0,6,11,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step328508 : Forces 13 101 13 [1,8,0,7,12,6,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328509 : Forces 13 101 13 [1,8,0,7,0,6,11,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233502 : Forces 13 101 12 [1,8,0,7,0,6,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328507⟩, True.intro⟩, step328508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233503 : Forces 13 101 12 [1,8,0,7,0,6,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152737 : Forces 13 101 11 [1,8,0,7,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233500⟩, True.intro⟩, step233501⟩, True.intro⟩, step233502⟩, True.intro⟩, True.intro⟩, step233503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233504 : Forces 13 101 12 [1,8,0,7,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step328510 : Forces 13 101 13 [1,8,11,7,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step328511 : Forces 13 101 13 [1,8,11,7,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step328512 : Forces 13 101 13 [1,8,11,7,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step328513 : Forces 13 101 13 [1,8,11,7,0,6,0,4,12,10,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step233505 : Forces 13 101 12 [1,8,11,7,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328511⟩, True.intro⟩, step328512⟩, True.intro⟩, step328513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328514 : Forces 13 101 13 [1,8,0,7,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step428217 : Forces 13 101 15 [1,8,12,7,11,6,0,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step428218 : Forces 13 101 15 [1,8,12,7,11,6,14,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step428219 : Forces 13 101 15 [1,8,12,7,11,6,0,4,14,10,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step394094 : Forces 13 101 14 [1,8,12,7,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428218⟩, True.intro⟩, step428219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328515 : Forces 13 101 13 [1,8,12,7,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step394094
  decide +kernel

theorem step328516 : Forces 13 101 13 [1,8,0,7,11,6,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step328517 : Forces 13 101 13 [1,8,0,7,11,6,0,4,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step233506 : Forces 13 101 12 [1,8,0,7,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328516⟩, True.intro⟩, step328517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233507 : Forces 13 101 12 [1,8,0,7,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step233508 : Forces 13 101 12 [1,8,0,7,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152738 : Forces 13 101 11 [1,8,0,7,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step233504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233505⟩, True.intro⟩, step233506⟩, True.intro⟩, step233507⟩, True.intro⟩, step233508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89790 : Forces 13 101 10 [1,8,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152734⟩, True.intro⟩, step152735⟩, True.intro⟩, step152736⟩, True.intro⟩, step152737⟩, step152738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43183 : Forces 13 101 9 [1,8,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89790
  decide +kernel

theorem step89791 : Forces 13 101 10 [1,0,8,7,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233509 : Forces 13 101 12 [1,9,8,7,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233510 : Forces 13 101 12 [1,9,8,7,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233511 : Forces 13 101 12 [1,9,8,7,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step233512 : Forces 13 101 12 [1,9,8,7,0,6,0,4,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step328518 : Forces 13 101 13 [1,9,8,7,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step328519 : Forces 13 101 13 [1,9,8,7,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328520 : Forces 13 101 13 [1,9,8,7,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328521 : Forces 13 101 13 [1,9,8,7,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233513 : Forces 13 101 12 [1,9,8,7,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328519⟩, True.intro⟩, step328520⟩, True.intro⟩, step328521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152739 : Forces 13 101 11 [1,9,8,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233510⟩, True.intro⟩, step233511⟩, True.intro⟩, step233512⟩, step233513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89792 : Forces 13 101 10 [1,9,8,7,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152739
  decide +kernel

theorem step89793 : Forces 13 101 10 [1,0,8,7,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step89794 : Forces 13 101 10 [1,0,8,7,0,6,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step152740 : Forces 13 101 11 [1,0,8,7,0,6,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step328522 : Forces 13 101 13 [1,10,8,7,0,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328523 : Forces 13 101 13 [1,10,8,7,12,6,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328524 : Forces 13 101 13 [1,10,8,7,0,6,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step328525 : Forces 13 101 13 [1,10,8,7,0,6,0,4,9,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step233514 : Forces 13 101 12 [1,10,8,7,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328523⟩, True.intro⟩, step328524⟩, True.intro⟩, True.intro⟩, step328525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152741 : Forces 13 101 11 [1,10,8,7,0,6,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233514
  decide +kernel

theorem step152742 : Forces 13 101 11 [1,0,8,7,10,6,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step233515 : Forces 13 101 12 [1,0,8,7,0,6,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step233516 : Forces 13 101 12 [1,11,8,7,0,6,10,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step233517 : Forces 13 101 12 [1,0,8,7,11,6,10,4,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step233518 : Forces 13 101 12 [1,0,8,7,0,6,10,4,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152743 : Forces 13 101 11 [1,0,8,7,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233516⟩, True.intro⟩, True.intro⟩, step233517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152744 : Forces 13 101 11 [1,0,8,7,0,6,0,4,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89795 : Forces 13 101 10 [1,0,8,7,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152741⟩, True.intro⟩, True.intro⟩, step152742⟩, True.intro⟩, step152743⟩, True.intro⟩, True.intro⟩, step152744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152745 : Forces 13 101 11 [1,0,8,7,0,6,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step394095 : Forces 13 101 14 [1,10,8,7,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step394096 : Forces 13 101 14 [1,10,8,7,13,6,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step394097 : Forces 13 101 14 [1,10,8,7,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394098 : Forces 13 101 14 [1,10,8,7,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step328526 : Forces 13 101 13 [1,10,8,7,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394096⟩, True.intro⟩, step394097⟩, True.intro⟩, step394098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233519 : Forces 13 101 12 [1,10,8,7,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328526
  decide +kernel

theorem step152746 : Forces 13 101 11 [1,10,8,7,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step233519
  decide +kernel

theorem step152747 : Forces 13 101 11 [1,0,8,7,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152748 : Forces 13 101 11 [1,0,8,7,0,6,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152749 : Forces 13 101 11 [1,0,8,7,0,6,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89796 : Forces 13 101 10 [1,0,8,7,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152746⟩, True.intro⟩, True.intro⟩, step152747⟩, True.intro⟩, step152748⟩, True.intro⟩, step152749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43184 : Forces 13 101 9 [1,0,8,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89792⟩, True.intro⟩, True.intro⟩, step89793⟩, True.intro⟩, step89794⟩, True.intro⟩, step89795⟩, step89796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89797 : Forces 13 101 10 [1,0,0,7,8,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e61072873905962882),(1,p 0x196494a099073073944922082),(1,p 0xca64a5044739838e1882)] ?_
  decide +kernel

theorem step233520 : Forces 13 101 12 [1,9,0,7,8,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233521 : Forces 13 101 12 [1,9,11,7,8,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step233522 : Forces 13 101 12 [1,9,0,7,8,6,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step233523 : Forces 13 101 12 [1,9,0,7,8,6,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233524 : Forces 13 101 12 [1,9,0,7,8,6,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step152750 : Forces 13 101 11 [1,9,0,7,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233522⟩, True.intro⟩, step233523⟩, step233524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89798 : Forces 13 101 10 [1,9,0,7,8,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152750
  decide +kernel

theorem step89799 : Forces 13 101 10 [1,0,9,7,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca1ce4162882),(834,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89800 : Forces 13 101 10 [1,0,0,7,8,6,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step89801 : Forces 13 101 10 [1,0,0,7,8,6,0,4,9,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89802 : Forces 13 101 10 [1,0,0,7,8,6,0,4,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43185 : Forces 13 101 9 [1,0,0,7,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89798⟩, step89799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89800⟩, True.intro⟩, step89801⟩, step89802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89803 : Forces 13 101 10 [1,0,0,7,0,6,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step233525 : Forces 13 101 12 [1,9,0,7,0,6,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step233526 : Forces 13 101 12 [1,9,11,7,0,6,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step233527 : Forces 13 101 12 [1,9,0,7,11,6,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step394099 : Forces 13 101 14 [1,9,0,7,0,6,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394100 : Forces 13 101 14 [1,9,13,7,0,6,8,4,11,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step394101 : Forces 13 101 14 [1,9,0,7,13,6,8,4,11,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step394102 : Forces 13 101 14 [1,9,0,7,0,6,8,4,11,13,3,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step328527 : Forces 13 101 13 [1,9,0,7,0,6,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step394099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394100⟩, True.intro⟩, step394101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233528 : Forces 13 101 12 [1,9,0,7,0,6,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step328527
  decide +kernel

theorem step233529 : Forces 13 101 12 [1,9,0,7,0,6,8,4,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step152751 : Forces 13 101 11 [1,9,0,7,0,6,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233526⟩, True.intro⟩, step233527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233528⟩, step233529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89804 : Forces 13 101 10 [1,9,0,7,0,6,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152751
  decide +kernel

theorem step152752 : Forces 13 101 11 [1,0,9,7,0,6,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152753 : Forces 13 101 11 [1,10,9,7,0,6,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step152754 : Forces 13 101 11 [1,0,9,7,10,6,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152755 : Forces 13 101 11 [1,0,9,7,0,6,8,4,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step152756 : Forces 13 101 11 [1,0,9,7,0,6,8,4,0,10,3,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a0524e252622394818a3122082),(1818,p 0x14a50a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step89805 : Forces 13 101 10 [1,0,9,7,0,6,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152753⟩, True.intro⟩, True.intro⟩, step152754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152755⟩, step152756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89806 : Forces 13 101 10 [1,0,0,7,9,6,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89807 : Forces 13 101 10 [1,0,0,7,0,6,8,4,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89808 : Forces 13 101 10 [1,0,0,7,0,6,8,4,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43186 : Forces 13 101 9 [1,0,0,7,0,6,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89804⟩, step89805⟩, True.intro⟩, step89806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89807⟩, step89808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89809 : Forces 13 101 10 [1,0,0,7,0,6,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step233530 : Forces 13 101 12 [1,9,0,7,0,6,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394103 : Forces 13 101 14 [1,9,11,7,0,6,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394104 : Forces 13 101 14 [1,9,11,7,13,6,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428220 : Forces 13 101 15 [1,9,11,7,0,6,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428221 : Forces 13 101 15 [1,9,11,7,14,6,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step428222 : Forces 13 101 15 [1,9,11,7,0,6,13,4,8,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394105 : Forces 13 101 14 [1,9,11,7,0,6,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394106 : Forces 13 101 14 [1,9,11,7,0,6,0,4,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328528 : Forces 13 101 13 [1,9,11,7,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394104⟩, True.intro⟩, step394105⟩, True.intro⟩, True.intro⟩, step394106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233531 : Forces 13 101 12 [1,9,11,7,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328528
  decide +kernel

theorem step233532 : Forces 13 101 12 [1,9,0,7,11,6,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step394107 : Forces 13 101 14 [1,9,0,7,0,6,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394108 : Forces 13 101 14 [1,9,13,7,0,6,11,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step394109 : Forces 13 101 14 [1,9,0,7,13,6,11,4,8,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step394110 : Forces 13 101 14 [1,9,0,7,0,6,11,4,8,13,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step328529 : Forces 13 101 13 [1,9,0,7,0,6,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394108⟩, True.intro⟩, step394109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233533 : Forces 13 101 12 [1,9,0,7,0,6,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328529
  decide +kernel

theorem step233534 : Forces 13 101 12 [1,9,0,7,0,6,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152757 : Forces 13 101 11 [1,9,0,7,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233531⟩, True.intro⟩, step233532⟩, True.intro⟩, step233533⟩, True.intro⟩, True.intro⟩, step233534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89810 : Forces 13 101 10 [1,9,0,7,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152757
  decide +kernel

theorem step152758 : Forces 13 101 11 [1,0,9,7,0,6,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step394111 : Forces 13 101 14 [1,10,9,7,0,6,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394112 : Forces 13 101 14 [1,10,9,7,13,6,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394113 : Forces 13 101 14 [1,10,9,7,0,6,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394114 : Forces 13 101 14 [1,10,9,7,0,6,0,4,8,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step328530 : Forces 13 101 13 [1,10,9,7,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394112⟩, True.intro⟩, step394113⟩, True.intro⟩, True.intro⟩, step394114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233535 : Forces 13 101 12 [1,10,9,7,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328530
  decide +kernel

theorem step152759 : Forces 13 101 11 [1,10,9,7,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233535
  decide +kernel

theorem step152760 : Forces 13 101 11 [1,0,9,7,10,6,0,4,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152761 : Forces 13 101 11 [1,0,9,7,0,6,10,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152762 : Forces 13 101 11 [1,0,9,7,0,6,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89811 : Forces 13 101 10 [1,0,9,7,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152759⟩, True.intro⟩, True.intro⟩, step152760⟩, True.intro⟩, step152761⟩, True.intro⟩, True.intro⟩, step152762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89812 : Forces 13 101 10 [1,0,0,7,9,6,0,4,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89813 : Forces 13 101 10 [1,0,0,7,0,6,9,4,8,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89814 : Forces 13 101 10 [1,0,0,7,0,6,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43187 : Forces 13 101 9 [1,0,0,7,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89810⟩, step89811⟩, True.intro⟩, step89812⟩, True.intro⟩, step89813⟩, True.intro⟩, True.intro⟩, step89814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89815 : Forces 13 101 10 [1,0,0,7,0,6,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step328531 : Forces 13 101 13 [1,9,0,7,0,6,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step428223 : Forces 13 101 15 [1,9,12,7,0,6,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step428224 : Forces 13 101 15 [1,9,12,7,14,6,0,4,0,8,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step442960 : Forces 13 101 16 [1,9,12,7,0,6,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442961 : Forces 13 101 16 [1,9,12,7,15,6,14,4,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442962 : Forces 13 101 16 [1,9,12,7,0,6,14,4,15,8,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step428225 : Forces 13 101 15 [1,9,12,7,0,6,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428226 : Forces 13 101 15 [1,9,12,7,0,6,0,4,14,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step394115 : Forces 13 101 14 [1,9,12,7,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428224⟩, True.intro⟩, step428225⟩, True.intro⟩, step428226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328532 : Forces 13 101 13 [1,9,12,7,0,6,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step394115
  decide +kernel

theorem step428227 : Forces 13 101 15 [1,9,0,7,12,6,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442963 : Forces 13 101 16 [1,9,14,7,12,6,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442964 : Forces 13 101 16 [1,9,14,7,12,6,15,4,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442965 : Forces 13 101 16 [1,9,14,7,12,6,0,4,15,8,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step428228 : Forces 13 101 15 [1,9,14,7,12,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442964⟩, True.intro⟩, step442965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428229 : Forces 13 101 15 [1,9,0,7,12,6,14,4,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428230 : Forces 13 101 15 [1,9,0,7,12,6,0,4,14,8,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step394116 : Forces 13 101 14 [1,9,0,7,12,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428229⟩, True.intro⟩, step428230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328533 : Forces 13 101 13 [1,9,0,7,12,6,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step394116
  decide +kernel

theorem step428231 : Forces 13 101 15 [1,9,0,7,0,6,12,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442966 : Forces 13 101 16 [1,9,14,7,0,6,12,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442967 : Forces 13 101 16 [1,9,14,7,15,6,12,4,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step442968 : Forces 13 101 16 [1,9,14,7,0,6,12,4,15,8,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step428232 : Forces 13 101 15 [1,9,14,7,0,6,12,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442969 : Forces 13 101 16 [1,9,0,7,14,6,12,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442970 : Forces 13 101 16 [1,9,15,7,14,6,12,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step442971 : Forces 13 101 16 [1,9,0,7,14,6,12,4,15,8,3,2] [] Required := by
  refine collision 4 7 7 12 32 ?_
  decide +kernel

theorem step428233 : Forces 13 101 15 [1,9,0,7,14,6,12,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428234 : Forces 13 101 15 [1,9,0,7,0,6,12,4,14,8,3,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step394117 : Forces 13 101 14 [1,9,0,7,0,6,12,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428232⟩, True.intro⟩, step428233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328534 : Forces 13 101 13 [1,9,0,7,0,6,12,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step394117
  decide +kernel

theorem step328535 : Forces 13 101 13 [1,9,0,7,0,6,0,4,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step233536 : Forces 13 101 12 [1,9,0,7,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step328531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328532⟩, True.intro⟩, step328533⟩, True.intro⟩, step328534⟩, True.intro⟩, step328535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152763 : Forces 13 101 11 [1,9,0,7,0,6,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step233536
  decide +kernel

theorem step89816 : Forces 13 101 10 [1,9,0,7,0,6,0,4,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step152763
  decide +kernel

theorem step152764 : Forces 13 101 11 [1,0,9,7,0,6,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152765 : Forces 13 101 11 [1,10,9,7,0,6,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152766 : Forces 13 101 11 [1,0,9,7,10,6,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152767 : Forces 13 101 11 [1,0,9,7,0,6,10,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152768 : Forces 13 101 11 [1,0,9,7,0,6,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89817 : Forces 13 101 10 [1,0,9,7,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152765⟩, True.intro⟩, True.intro⟩, step152766⟩, True.intro⟩, step152767⟩, True.intro⟩, step152768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152769 : Forces 13 101 11 [1,0,0,7,9,6,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e61072873905962882),(1,p 0x6494a099073073944922082),(1,p 0x264a5044739838e1882)] ?_
  decide +kernel

theorem step152770 : Forces 13 101 11 [1,10,0,7,9,6,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152771 : Forces 13 101 11 [1,0,10,7,9,6,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152772 : Forces 13 101 11 [1,0,0,7,9,6,10,4,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152773 : Forces 13 101 11 [1,0,0,7,9,6,0,4,10,8,3,2] [] Required := by
  refine collision 3 6 7 10 22 ?_
  decide +kernel

theorem step89818 : Forces 13 101 10 [1,0,0,7,9,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152770⟩, step152771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152772⟩, True.intro⟩, step152773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89819 : Forces 13 101 10 [1,0,0,7,0,6,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89820 : Forces 13 101 10 [1,0,0,7,0,6,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43188 : Forces 13 101 9 [1,0,0,7,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89816⟩, step89817⟩, True.intro⟩, step89818⟩, True.intro⟩, step89819⟩, True.intro⟩, step89820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19329 : Forces 13 101 8 [1,0,0,7,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43183⟩, step43184⟩, True.intro⟩, step43185⟩, True.intro⟩, step43186⟩, True.intro⟩, step43187⟩, step43188⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
