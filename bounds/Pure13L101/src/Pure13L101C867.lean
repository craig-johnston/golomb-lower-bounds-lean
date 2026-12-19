import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69387 : Forces 13 101 10 [1,3,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126392 : Forces 13 101 11 [1,3,9,0,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step200485 : Forces 13 101 12 [1,3,9,10,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step200486 : Forces 13 101 12 [1,3,9,10,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step200487 : Forces 13 101 12 [1,3,9,10,0,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step414551 : Forces 13 101 15 [1,3,9,10,0,5,0,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step414552 : Forces 13 101 15 [1,3,9,10,14,5,0,7,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step414553 : Forces 13 101 15 [1,3,9,10,0,5,14,7,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step414554 : Forces 13 101 15 [1,3,9,10,0,5,0,7,11,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step369952 : Forces 13 101 14 [1,3,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step414551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414552⟩, True.intro⟩, step414553⟩, True.intro⟩, True.intro⟩, step414554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290605 : Forces 13 101 13 [1,3,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step369952
  decide +kernel

theorem step200488 : Forces 13 101 12 [1,3,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step290605
  decide +kernel

theorem step200489 : Forces 13 101 12 [1,3,9,10,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step126393 : Forces 13 101 11 [1,3,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200486⟩, True.intro⟩, step200487⟩, True.intro⟩, step200488⟩, step200489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126394 : Forces 13 101 11 [1,3,9,0,10,5,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step126395 : Forces 13 101 11 [1,3,9,0,0,5,10,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step200490 : Forces 13 101 12 [1,3,9,0,0,5,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step414555 : Forces 13 101 15 [1,3,9,11,0,5,0,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step436552 : Forces 13 101 16 [1,3,9,11,14,5,0,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436553 : Forces 13 101 16 [1,3,9,11,14,5,15,7,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step436554 : Forces 13 101 16 [1,3,9,11,14,5,0,7,10,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step414556 : Forces 13 101 15 [1,3,9,11,14,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step436552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436553⟩, True.intro⟩, True.intro⟩, step436554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436555 : Forces 13 101 16 [1,3,9,11,0,5,14,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436556 : Forces 13 101 16 [1,3,9,11,15,5,14,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step436557 : Forces 13 101 16 [1,3,9,11,0,5,14,7,10,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step414557 : Forces 13 101 15 [1,3,9,11,0,5,14,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step436555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414558 : Forces 13 101 15 [1,3,9,11,0,5,0,7,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step369953 : Forces 13 101 14 [1,3,9,11,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step414555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414556⟩, True.intro⟩, step414557⟩, True.intro⟩, True.intro⟩, step414558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290606 : Forces 13 101 13 [1,3,9,11,0,5,0,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step369953
  decide +kernel

theorem step200491 : Forces 13 101 12 [1,3,9,11,0,5,0,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step290606
  decide +kernel

theorem step200492 : Forces 13 101 12 [1,3,9,0,11,5,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step200493 : Forces 13 101 12 [1,3,9,0,0,5,11,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step200494 : Forces 13 101 12 [1,3,9,0,0,5,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126396 : Forces 13 101 11 [1,3,9,0,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step200490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200491⟩, step200492⟩, True.intro⟩, step200493⟩, True.intro⟩, True.intro⟩, step200494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200495 : Forces 13 101 12 [1,3,9,0,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step200496 : Forces 13 101 12 [1,3,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step200497 : Forces 13 101 12 [1,3,9,0,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200498 : Forces 13 101 12 [1,3,9,0,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200499 : Forces 13 101 12 [1,3,9,0,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126397 : Forces 13 101 11 [1,3,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step200495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200496⟩, step200497⟩, True.intro⟩, step200498⟩, True.intro⟩, step200499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69388 : Forces 13 101 10 [1,3,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step126392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126393⟩, step126394⟩, True.intro⟩, step126395⟩, True.intro⟩, step126396⟩, step126397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126398 : Forces 13 101 11 [1,3,0,9,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200500 : Forces 13 101 12 [1,3,10,9,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step200501 : Forces 13 101 12 [1,3,10,9,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step200502 : Forces 13 101 12 [1,3,10,9,0,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step290607 : Forces 13 101 13 [1,3,10,9,0,5,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290608 : Forces 13 101 13 [1,3,10,9,12,5,0,7,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step290609 : Forces 13 101 13 [1,3,10,9,0,5,12,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step290610 : Forces 13 101 13 [1,3,10,9,0,5,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200503 : Forces 13 101 12 [1,3,10,9,0,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290608⟩, True.intro⟩, step290609⟩, True.intro⟩, True.intro⟩, step290610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200504 : Forces 13 101 12 [1,3,10,9,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step126399 : Forces 13 101 11 [1,3,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200501⟩, True.intro⟩, step200502⟩, True.intro⟩, step200503⟩, step200504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200505 : Forces 13 101 12 [1,3,0,9,10,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200506 : Forces 13 101 12 [1,3,11,9,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290611 : Forces 13 101 13 [1,3,0,9,10,5,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290612 : Forces 13 101 13 [1,3,12,9,10,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290613 : Forces 13 101 13 [1,3,0,9,10,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290614 : Forces 13 101 13 [1,3,0,9,10,5,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step200507 : Forces 13 101 12 [1,3,0,9,10,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step290611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290613⟩, step290614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290615 : Forces 13 101 13 [1,3,0,9,10,5,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290616 : Forces 13 101 13 [1,3,12,9,10,5,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290617 : Forces 13 101 13 [1,3,0,9,10,5,12,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step290618 : Forces 13 101 13 [1,3,0,9,10,5,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200508 : Forces 13 101 12 [1,3,0,9,10,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290617⟩, True.intro⟩, True.intro⟩, step290618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200509 : Forces 13 101 12 [1,3,0,9,10,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126400 : Forces 13 101 11 [1,3,0,9,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200507⟩, True.intro⟩, step200508⟩, step200509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200510 : Forces 13 101 12 [1,3,0,9,0,5,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200511 : Forces 13 101 12 [1,3,11,9,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290619 : Forces 13 101 13 [1,3,0,9,11,5,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290620 : Forces 13 101 13 [1,3,12,9,11,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369954 : Forces 13 101 14 [1,3,0,9,11,5,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369955 : Forces 13 101 14 [1,3,13,9,11,5,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step369956 : Forces 13 101 14 [1,3,0,9,11,5,10,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290621 : Forces 13 101 13 [1,3,0,9,11,5,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step369954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290622 : Forces 13 101 13 [1,3,0,9,11,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200512 : Forces 13 101 12 [1,3,0,9,11,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step290619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290621⟩, step290622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290623 : Forces 13 101 13 [1,3,0,9,0,5,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290624 : Forces 13 101 13 [1,3,12,9,0,5,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290625 : Forces 13 101 13 [1,3,0,9,12,5,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step290626 : Forces 13 101 13 [1,3,0,9,0,5,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200513 : Forces 13 101 12 [1,3,0,9,0,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290624⟩, True.intro⟩, step290625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200514 : Forces 13 101 12 [1,3,0,9,0,5,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step126401 : Forces 13 101 11 [1,3,0,9,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200511⟩, True.intro⟩, step200512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200513⟩, step200514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200515 : Forces 13 101 12 [1,3,0,9,0,5,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290627 : Forces 13 101 13 [1,3,11,9,0,5,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290628 : Forces 13 101 13 [1,3,11,9,12,5,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290629 : Forces 13 101 13 [1,3,11,9,0,5,12,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290630 : Forces 13 101 13 [1,3,11,9,0,5,0,7,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step200516 : Forces 13 101 12 [1,3,11,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290628⟩, True.intro⟩, step290629⟩, True.intro⟩, True.intro⟩, step290630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290631 : Forces 13 101 13 [1,3,0,9,11,5,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290632 : Forces 13 101 13 [1,3,12,9,11,5,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290633 : Forces 13 101 13 [1,3,0,9,11,5,12,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290634 : Forces 13 101 13 [1,3,0,9,11,5,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200517 : Forces 13 101 12 [1,3,0,9,11,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290633⟩, True.intro⟩, True.intro⟩, step290634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290635 : Forces 13 101 13 [1,3,0,9,0,5,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290636 : Forces 13 101 13 [1,3,12,9,0,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290637 : Forces 13 101 13 [1,3,0,9,12,5,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290638 : Forces 13 101 13 [1,3,0,9,0,5,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step200518 : Forces 13 101 12 [1,3,0,9,0,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290636⟩, True.intro⟩, step290637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200519 : Forces 13 101 12 [1,3,0,9,0,5,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126402 : Forces 13 101 11 [1,3,0,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step200515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200516⟩, True.intro⟩, step200517⟩, True.intro⟩, step200518⟩, True.intro⟩, True.intro⟩, step200519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200520 : Forces 13 101 12 [1,3,0,9,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200521 : Forces 13 101 12 [1,3,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step200522 : Forces 13 101 12 [1,3,0,9,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200523 : Forces 13 101 12 [1,3,0,9,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200524 : Forces 13 101 12 [1,3,0,9,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126403 : Forces 13 101 11 [1,3,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step200520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200521⟩, True.intro⟩, step200522⟩, True.intro⟩, step200523⟩, True.intro⟩, step200524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69389 : Forces 13 101 10 [1,3,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step126398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126399⟩, True.intro⟩, step126400⟩, True.intro⟩, step126401⟩, True.intro⟩, step126402⟩, step126403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126404 : Forces 13 101 11 [1,3,0,0,9,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step126405 : Forces 13 101 11 [1,3,10,0,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step200525 : Forces 13 101 12 [1,3,0,10,9,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200526 : Forces 13 101 12 [1,3,11,10,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290639 : Forces 13 101 13 [1,3,0,10,9,5,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290640 : Forces 13 101 13 [1,3,12,10,9,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290641 : Forces 13 101 13 [1,3,0,10,9,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290642 : Forces 13 101 13 [1,3,0,10,9,5,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step200527 : Forces 13 101 12 [1,3,0,10,9,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step290639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290641⟩, step290642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290643 : Forces 13 101 13 [1,3,0,10,9,5,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290644 : Forces 13 101 13 [1,3,12,10,9,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step290645 : Forces 13 101 13 [1,3,0,10,9,5,12,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step290646 : Forces 13 101 13 [1,3,0,10,9,5,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200528 : Forces 13 101 12 [1,3,0,10,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290645⟩, True.intro⟩, True.intro⟩, step290646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200529 : Forces 13 101 12 [1,3,0,10,9,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126406 : Forces 13 101 11 [1,3,0,10,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200527⟩, True.intro⟩, step200528⟩, step200529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200530 : Forces 13 101 12 [1,3,0,0,9,5,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200531 : Forces 13 101 12 [1,3,11,0,9,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290647 : Forces 13 101 13 [1,3,0,11,9,5,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290648 : Forces 13 101 13 [1,3,12,11,9,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369957 : Forces 13 101 14 [1,3,0,11,9,5,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369958 : Forces 13 101 14 [1,3,13,11,9,5,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step369959 : Forces 13 101 14 [1,3,0,11,9,5,10,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290649 : Forces 13 101 13 [1,3,0,11,9,5,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step369957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290650 : Forces 13 101 13 [1,3,0,11,9,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200532 : Forces 13 101 12 [1,3,0,11,9,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step290647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290649⟩, step290650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290651 : Forces 13 101 13 [1,3,0,0,9,5,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290652 : Forces 13 101 13 [1,3,12,0,9,5,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369960 : Forces 13 101 14 [1,3,0,12,9,5,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369961 : Forces 13 101 14 [1,3,13,12,9,5,10,7,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step369962 : Forces 13 101 14 [1,3,0,12,9,5,10,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290653 : Forces 13 101 13 [1,3,0,12,9,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step369960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290654 : Forces 13 101 13 [1,3,0,0,9,5,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200533 : Forces 13 101 12 [1,3,0,0,9,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290652⟩, step290653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200534 : Forces 13 101 12 [1,3,0,0,9,5,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step126407 : Forces 13 101 11 [1,3,0,0,9,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200531⟩, step200532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200533⟩, step200534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200535 : Forces 13 101 12 [1,3,0,0,9,5,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step200536 : Forces 13 101 12 [1,3,11,0,9,5,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290655 : Forces 13 101 13 [1,3,0,11,9,5,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290656 : Forces 13 101 13 [1,3,12,11,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step290657 : Forces 13 101 13 [1,3,0,11,9,5,12,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290658 : Forces 13 101 13 [1,3,0,11,9,5,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200537 : Forces 13 101 12 [1,3,0,11,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290657⟩, True.intro⟩, True.intro⟩, step290658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290659 : Forces 13 101 13 [1,3,0,0,9,5,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290660 : Forces 13 101 13 [1,3,12,0,9,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step369963 : Forces 13 101 14 [1,3,0,12,9,5,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369964 : Forces 13 101 14 [1,3,13,12,9,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step369965 : Forces 13 101 14 [1,3,0,12,9,5,11,7,10,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290661 : Forces 13 101 13 [1,3,0,12,9,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step369963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290662 : Forces 13 101 13 [1,3,0,0,9,5,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step200538 : Forces 13 101 12 [1,3,0,0,9,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290660⟩, step290661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200539 : Forces 13 101 12 [1,3,0,0,9,5,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126408 : Forces 13 101 11 [1,3,0,0,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step200535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200536⟩, step200537⟩, True.intro⟩, True.intro⟩, step200538⟩, True.intro⟩, True.intro⟩, step200539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200540 : Forces 13 101 12 [1,3,0,0,9,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step200541 : Forces 13 101 12 [1,3,11,0,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290663 : Forces 13 101 13 [1,3,0,11,9,5,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290664 : Forces 13 101 13 [1,3,12,11,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step369966 : Forces 13 101 14 [1,3,0,11,9,5,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step369967 : Forces 13 101 14 [1,3,13,11,9,5,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369968 : Forces 13 101 14 [1,3,0,11,9,5,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step290665 : Forces 13 101 13 [1,3,0,11,9,5,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step369966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369969 : Forces 13 101 14 [1,3,0,11,9,5,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369970 : Forces 13 101 14 [1,3,13,11,9,5,0,7,12,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step369971 : Forces 13 101 14 [1,3,0,11,9,5,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step290666 : Forces 13 101 13 [1,3,0,11,9,5,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step369969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200542 : Forces 13 101 12 [1,3,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step290663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290665⟩, True.intro⟩, step290666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200543 : Forces 13 101 12 [1,3,0,0,9,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step200544 : Forces 13 101 12 [1,3,0,0,9,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126409 : Forces 13 101 11 [1,3,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step200540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200541⟩, step200542⟩, True.intro⟩, True.intro⟩, step200543⟩, True.intro⟩, step200544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69390 : Forces 13 101 10 [1,3,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step126404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126405⟩, step126406⟩, True.intro⟩, True.intro⟩, step126407⟩, True.intro⟩, step126408⟩, step126409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126410 : Forces 13 101 11 [1,3,0,0,0,5,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step126411 : Forces 13 101 11 [1,3,10,0,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step200545 : Forces 13 101 12 [1,3,0,10,0,5,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200546 : Forces 13 101 12 [1,3,11,10,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step200547 : Forces 13 101 12 [1,3,0,10,11,5,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step290667 : Forces 13 101 13 [1,3,0,10,0,5,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290668 : Forces 13 101 13 [1,3,12,10,0,5,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step290669 : Forces 13 101 13 [1,3,0,10,12,5,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step290670 : Forces 13 101 13 [1,3,0,10,0,5,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200548 : Forces 13 101 12 [1,3,0,10,0,5,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290668⟩, True.intro⟩, step290669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290671 : Forces 13 101 13 [1,3,0,10,0,5,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290672 : Forces 13 101 13 [1,3,12,10,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step290673 : Forces 13 101 13 [1,3,0,10,12,5,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290674 : Forces 13 101 13 [1,3,0,10,0,5,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200549 : Forces 13 101 12 [1,3,0,10,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step290671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290672⟩, True.intro⟩, step290673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126412 : Forces 13 101 11 [1,3,0,10,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200546⟩, True.intro⟩, step200547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200548⟩, step200549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200550 : Forces 13 101 12 [1,3,0,0,10,5,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step200551 : Forces 13 101 12 [1,3,11,0,10,5,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200552 : Forces 13 101 12 [1,3,0,11,10,5,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step290675 : Forces 13 101 13 [1,3,0,0,10,5,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290676 : Forces 13 101 13 [1,3,12,0,10,5,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step290677 : Forces 13 101 13 [1,3,0,12,10,5,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step290678 : Forces 13 101 13 [1,3,0,0,10,5,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200553 : Forces 13 101 12 [1,3,0,0,10,5,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step290675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290676⟩, step290677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290679 : Forces 13 101 13 [1,3,0,0,10,5,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step290680 : Forces 13 101 13 [1,3,12,0,10,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step369972 : Forces 13 101 14 [1,3,0,12,10,5,9,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step369973 : Forces 13 101 14 [1,3,13,12,10,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369974 : Forces 13 101 14 [1,3,0,12,10,5,9,7,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step290681 : Forces 13 101 13 [1,3,0,12,10,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step369972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290682 : Forces 13 101 13 [1,3,0,0,10,5,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200554 : Forces 13 101 12 [1,3,0,0,10,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step290679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290680⟩, step290681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126413 : Forces 13 101 11 [1,3,0,0,10,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step200550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200551⟩, step200552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200553⟩, step200554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200555 : Forces 13 101 12 [1,3,0,0,0,5,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200556 : Forces 13 101 12 [1,3,11,0,0,5,9,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290683 : Forces 13 101 13 [1,3,0,11,0,5,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290684 : Forces 13 101 13 [1,3,12,11,0,5,9,7,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step290685 : Forces 13 101 13 [1,3,0,11,12,5,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290686 : Forces 13 101 13 [1,3,0,11,0,5,9,7,10,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step200557 : Forces 13 101 12 [1,3,0,11,0,5,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step290683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290684⟩, True.intro⟩, step290685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200558 : Forces 13 101 12 [1,3,0,0,11,5,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step200559 : Forces 13 101 12 [1,3,0,0,0,5,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126414 : Forces 13 101 11 [1,3,0,0,0,5,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step200555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200556⟩, step200557⟩, step200558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126415 : Forces 13 101 11 [1,3,0,0,0,5,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step69391 : Forces 13 101 10 [1,3,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step126410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126411⟩, step126412⟩, step126413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126414⟩, step126415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126416 : Forces 13 101 11 [1,3,0,0,0,5,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step200560 : Forces 13 101 12 [1,3,10,0,0,5,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step290687 : Forces 13 101 13 [1,3,10,11,0,5,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step436558 : Forces 13 101 16 [1,3,10,11,12,5,0,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436559 : Forces 13 101 16 [1,3,10,11,12,5,15,7,9,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step436560 : Forces 13 101 16 [1,3,10,11,12,5,0,7,9,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step414559 : Forces 13 101 15 [1,3,10,11,12,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step436558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436559⟩, True.intro⟩, True.intro⟩, step436560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369975 : Forces 13 101 14 [1,3,10,11,12,5,0,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414559
  decide +kernel

theorem step290688 : Forces 13 101 13 [1,3,10,11,12,5,0,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step369975
  decide +kernel

theorem step290689 : Forces 13 101 13 [1,3,10,11,0,5,12,7,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step290690 : Forces 13 101 13 [1,3,10,11,0,5,0,7,9,12,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step200561 : Forces 13 101 12 [1,3,10,11,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step290687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290688⟩, True.intro⟩, step290689⟩, True.intro⟩, True.intro⟩, step290690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200562 : Forces 13 101 12 [1,3,10,0,11,5,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200563 : Forces 13 101 12 [1,3,10,0,0,5,11,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step200564 : Forces 13 101 12 [1,3,10,0,0,5,0,7,9,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step126417 : Forces 13 101 11 [1,3,10,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step200560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200561⟩, step200562⟩, True.intro⟩, step200563⟩, True.intro⟩, True.intro⟩, step200564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200565 : Forces 13 101 12 [1,3,0,10,0,5,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290691 : Forces 13 101 13 [1,3,11,10,0,5,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step369976 : Forces 13 101 14 [1,3,11,10,12,5,0,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step369977 : Forces 13 101 14 [1,3,11,10,12,5,13,7,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step369978 : Forces 13 101 14 [1,3,11,10,12,5,0,7,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step290692 : Forces 13 101 13 [1,3,11,10,12,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step369976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369977⟩, True.intro⟩, True.intro⟩, step369978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290693 : Forces 13 101 13 [1,3,11,10,0,5,12,7,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step290694 : Forces 13 101 13 [1,3,11,10,0,5,0,7,9,12,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step200566 : Forces 13 101 12 [1,3,11,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step290691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290692⟩, True.intro⟩, step290693⟩, True.intro⟩, True.intro⟩, step290694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200567 : Forces 13 101 12 [1,3,0,10,11,5,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200568 : Forces 13 101 12 [1,3,0,10,0,5,11,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290695 : Forces 13 101 13 [1,3,0,10,0,5,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290696 : Forces 13 101 13 [1,3,12,10,0,5,0,7,9,11,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step290697 : Forces 13 101 13 [1,3,0,10,12,5,0,7,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290698 : Forces 13 101 13 [1,3,0,10,0,5,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step200569 : Forces 13 101 12 [1,3,0,10,0,5,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step290695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290696⟩, True.intro⟩, step290697⟩, True.intro⟩, step290698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126418 : Forces 13 101 11 [1,3,0,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step200565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200566⟩, True.intro⟩, step200567⟩, True.intro⟩, step200568⟩, True.intro⟩, True.intro⟩, step200569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200570 : Forces 13 101 12 [1,3,0,0,10,5,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step200571 : Forces 13 101 12 [1,3,11,0,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290699 : Forces 13 101 13 [1,3,0,11,10,5,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290700 : Forces 13 101 13 [1,3,12,11,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step369979 : Forces 13 101 14 [1,3,0,11,10,5,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369980 : Forces 13 101 14 [1,3,13,11,10,5,12,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369981 : Forces 13 101 14 [1,3,0,11,10,5,12,7,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step290701 : Forces 13 101 13 [1,3,0,11,10,5,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step369979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290702 : Forces 13 101 13 [1,3,0,11,10,5,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step200572 : Forces 13 101 12 [1,3,0,11,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step290699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290701⟩, True.intro⟩, True.intro⟩, step290702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200573 : Forces 13 101 12 [1,3,0,0,10,5,11,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290703 : Forces 13 101 13 [1,3,0,0,10,5,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290704 : Forces 13 101 13 [1,3,12,0,10,5,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290705 : Forces 13 101 13 [1,3,0,12,10,5,0,7,9,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step290706 : Forces 13 101 13 [1,3,0,0,10,5,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step200574 : Forces 13 101 12 [1,3,0,0,10,5,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step290703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290704⟩, step290705⟩, True.intro⟩, True.intro⟩, step290706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126419 : Forces 13 101 11 [1,3,0,0,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step200570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200571⟩, step200572⟩, True.intro⟩, True.intro⟩, step200573⟩, True.intro⟩, True.intro⟩, step200574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200575 : Forces 13 101 12 [1,3,0,0,0,5,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200576 : Forces 13 101 12 [1,3,11,0,0,5,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290707 : Forces 13 101 13 [1,3,0,11,0,5,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290708 : Forces 13 101 13 [1,3,12,11,0,5,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290709 : Forces 13 101 13 [1,3,0,11,12,5,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step290710 : Forces 13 101 13 [1,3,0,11,0,5,10,7,9,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step200577 : Forces 13 101 12 [1,3,0,11,0,5,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step290707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290708⟩, True.intro⟩, step290709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200578 : Forces 13 101 12 [1,3,0,0,11,5,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200579 : Forces 13 101 12 [1,3,0,0,0,5,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step126420 : Forces 13 101 11 [1,3,0,0,0,5,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step200575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200576⟩, step200577⟩, step200578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126421 : Forces 13 101 11 [1,3,0,0,0,5,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69392 : Forces 13 101 10 [1,3,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step126416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126417⟩, step126418⟩, step126419⟩, True.intro⟩, step126420⟩, True.intro⟩, True.intro⟩, step126421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126422 : Forces 13 101 11 [1,3,0,0,0,5,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step200580 : Forces 13 101 12 [1,3,10,0,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step200581 : Forces 13 101 12 [1,3,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step200582 : Forces 13 101 12 [1,3,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step200583 : Forces 13 101 12 [1,3,10,0,0,5,11,7,0,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525281a48841842082102),(1666,p 0x1325281a2108),(1667,p 0x25291a2108)] ?_
  decide +kernel

theorem step200584 : Forces 13 101 12 [1,3,10,0,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step126423 : Forces 13 101 11 [1,3,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step200580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200581⟩, step200582⟩, True.intro⟩, step200583⟩, True.intro⟩, step200584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200585 : Forces 13 101 12 [1,3,0,10,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200586 : Forces 13 101 12 [1,3,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step290711 : Forces 13 101 13 [1,3,0,10,11,5,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290712 : Forces 13 101 13 [1,3,12,10,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290713 : Forces 13 101 13 [1,3,0,10,11,5,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step290714 : Forces 13 101 13 [1,3,0,10,11,5,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step200587 : Forces 13 101 12 [1,3,0,10,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step290711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290713⟩, True.intro⟩, step290714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290715 : Forces 13 101 13 [1,3,0,10,0,5,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290716 : Forces 13 101 13 [1,3,12,10,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290717 : Forces 13 101 13 [1,3,0,10,12,5,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step369982 : Forces 13 101 14 [1,3,0,10,0,5,11,7,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369983 : Forces 13 101 14 [1,3,13,10,0,5,11,7,12,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369984 : Forces 13 101 14 [1,3,0,10,13,5,11,7,12,9,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step290718 : Forces 13 101 13 [1,3,0,10,0,5,11,7,12,9,6,2] [] Required := by
  refine splitGap ?_ step369982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369983⟩, True.intro⟩, step369984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200588 : Forces 13 101 12 [1,3,0,10,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step290715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290716⟩, True.intro⟩, step290717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290719 : Forces 13 101 13 [1,3,0,10,0,5,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290720 : Forces 13 101 13 [1,3,12,10,0,5,0,7,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290721 : Forces 13 101 13 [1,3,0,10,12,5,0,7,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290722 : Forces 13 101 13 [1,3,0,10,0,5,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step200589 : Forces 13 101 12 [1,3,0,10,0,5,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step290719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290720⟩, True.intro⟩, step290721⟩, True.intro⟩, step290722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126424 : Forces 13 101 11 [1,3,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step200585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200586⟩, True.intro⟩, step200587⟩, True.intro⟩, step200588⟩, True.intro⟩, step200589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126425 : Forces 13 101 11 [1,3,0,0,10,5,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126426 : Forces 13 101 11 [1,3,0,0,0,5,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step126427 : Forces 13 101 11 [1,3,0,0,0,5,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step69393 : Forces 13 101 10 [1,3,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step126422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126423⟩, step126424⟩, step126425⟩, True.intro⟩, step126426⟩, True.intro⟩, step126427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32473 : Forces 13 101 9 [1,3,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step69387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69388⟩, step69389⟩, step69390⟩, True.intro⟩, step69391⟩, True.intro⟩, step69392⟩, step69393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14504 : Forces 13 101 8 [1,3,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32473
  decide +kernel

end Pure13L101
