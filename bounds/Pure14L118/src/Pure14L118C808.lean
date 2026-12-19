import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38341 : Forces 14 118 11 [1,7,0,0,4,9,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step72609 : Forces 14 118 12 [1,7,10,0,4,9,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72610 : Forces 14 118 12 [1,7,10,11,4,9,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step119664 : Forces 14 118 13 [1,7,10,0,4,9,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119665 : Forces 14 118 13 [1,7,10,12,4,9,11,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step170139 : Forces 14 118 15 [1,7,10,0,4,9,11,12,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170140 : Forces 14 118 15 [1,7,10,14,4,9,11,12,0,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step170141 : Forces 14 118 15 [1,7,10,0,4,9,11,12,14,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step170142 : Forces 14 118 15 [1,7,10,0,4,9,11,12,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153712 : Forces 14 118 14 [1,7,10,0,4,9,11,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170141⟩, True.intro⟩, step170142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119666 : Forces 14 118 13 [1,7,10,0,4,9,11,12,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153712
  decide +kernel

theorem step119667 : Forces 14 118 13 [1,7,10,0,4,9,11,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119668 : Forces 14 118 13 [1,7,10,0,4,9,11,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72611 : Forces 14 118 12 [1,7,10,0,4,9,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119666⟩, step119667⟩, True.intro⟩, step119668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119669 : Forces 14 118 13 [1,7,10,0,4,9,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119670 : Forces 14 118 13 [1,7,10,12,4,9,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170143 : Forces 14 118 15 [1,7,10,0,4,9,12,11,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170144 : Forces 14 118 15 [1,7,10,14,4,9,12,11,0,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step170145 : Forces 14 118 15 [1,7,10,0,4,9,12,11,14,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step170146 : Forces 14 118 15 [1,7,10,0,4,9,12,11,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153713 : Forces 14 118 14 [1,7,10,0,4,9,12,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170145⟩, True.intro⟩, step170146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119671 : Forces 14 118 13 [1,7,10,0,4,9,12,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153713
  decide +kernel

theorem step119672 : Forces 14 118 13 [1,7,10,0,4,9,0,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119673 : Forces 14 118 13 [1,7,10,0,4,9,0,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72612 : Forces 14 118 12 [1,7,10,0,4,9,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119670⟩, True.intro⟩, True.intro⟩, step119671⟩, True.intro⟩, step119672⟩, True.intro⟩, step119673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72613 : Forces 14 118 12 [1,7,10,0,4,9,0,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72614 : Forces 14 118 12 [1,7,10,0,4,9,0,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38342 : Forces 14 118 11 [1,7,10,0,4,9,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72610⟩, True.intro⟩, True.intro⟩, step72611⟩, step72612⟩, step72613⟩, True.intro⟩, step72614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38343 : Forces 14 118 11 [1,7,0,10,4,9,0,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step72615 : Forces 14 118 12 [1,7,0,0,4,9,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step72616 : Forces 14 118 12 [1,7,11,0,4,9,10,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step72617 : Forces 14 118 12 [1,7,0,11,4,9,10,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(185,p 0x1b356a32a928388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step119674 : Forces 14 118 13 [1,7,0,0,4,9,10,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119675 : Forces 14 118 13 [1,7,12,0,4,9,10,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step119676 : Forces 14 118 13 [1,7,0,12,4,9,10,11,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119677 : Forces 14 118 13 [1,7,0,0,4,9,10,11,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step119678 : Forces 14 118 13 [1,7,0,0,4,9,10,11,0,6,12,3,2] [] Required := by
  refine collision 4 7 9 13 23 ?_
  decide +kernel

theorem step72618 : Forces 14 118 12 [1,7,0,0,4,9,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119675⟩, step119676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119677⟩, True.intro⟩, step119678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72619 : Forces 14 118 12 [1,7,0,0,4,9,10,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(741,p 0x366ad435692e520e250612828f34518828c2),(123,p 0x366ad435692a520e250610828f34518828c2),(247,p 0x6cd5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step72620 : Forces 14 118 12 [1,7,0,0,4,9,10,0,0,6,11,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb6520e250612828f34618830c2),(1,p 0x553210710830d2c318818c2),(1,p 0x2a990838b1c318818c2)] ?_
  decide +kernel

theorem step38344 : Forces 14 118 11 [1,7,0,0,4,9,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72616⟩, step72617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72618⟩, step72619⟩, True.intro⟩, step72620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72621 : Forces 14 118 12 [1,7,0,0,4,9,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119679 : Forces 14 118 13 [1,7,11,0,4,9,0,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119680 : Forces 14 118 13 [1,7,11,12,4,9,0,10,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170147 : Forces 14 118 15 [1,7,11,0,4,9,12,10,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170148 : Forces 14 118 15 [1,7,11,14,4,9,12,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step178923 : Forces 14 118 16 [1,7,11,0,4,9,12,10,14,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178924 : Forces 14 118 16 [1,7,11,15,4,9,12,10,14,6,0,3,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step178925 : Forces 14 118 16 [1,7,11,0,4,9,12,10,14,6,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170149 : Forces 14 118 15 [1,7,11,0,4,9,12,10,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step178923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170150 : Forces 14 118 15 [1,7,11,0,4,9,12,10,0,6,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153714 : Forces 14 118 14 [1,7,11,0,4,9,12,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170149⟩, True.intro⟩, step170150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119681 : Forces 14 118 13 [1,7,11,0,4,9,12,10,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153714
  decide +kernel

theorem step119682 : Forces 14 118 13 [1,7,11,0,4,9,0,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step119683 : Forces 14 118 13 [1,7,11,0,4,9,0,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step72622 : Forces 14 118 12 [1,7,11,0,4,9,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119680⟩, True.intro⟩, True.intro⟩, step119681⟩, True.intro⟩, step119682⟩, True.intro⟩, step119683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72623 : Forces 14 118 12 [1,7,0,11,4,9,0,10,0,6,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x366ad46cb4a0a92730839439c834518828c2),(185,p 0x366ad464a4a0990730839439c834518828c2),(185,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step119684 : Forces 14 118 13 [1,7,0,0,4,9,11,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119685 : Forces 14 118 13 [1,7,12,0,4,9,11,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step119686 : Forces 14 118 13 [1,7,0,12,4,9,11,10,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119687 : Forces 14 118 13 [1,7,0,0,4,9,11,10,12,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad435691ab4113c618830c2),(555,p 0xd9ab50d1c318818c2)] ?_
  decide +kernel

theorem step119688 : Forces 14 118 13 [1,7,0,0,4,9,11,10,0,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step72624 : Forces 14 118 12 [1,7,0,0,4,9,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119685⟩, step119686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119687⟩, True.intro⟩, step119688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72625 : Forces 14 118 12 [1,7,0,0,4,9,0,10,11,6,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72626 : Forces 14 118 12 [1,7,0,0,4,9,0,10,0,6,11,3,2] [] Required := by
  refine priced 10004 [(426,p 0xd9a941524e612729134618830c2),(212,p 0xa94941120e610728d2c418820c2),(213,p 0xa92941120e60e728d24318818c2),(851,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step38345 : Forces 14 118 11 [1,7,0,0,4,9,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72622⟩, step72623⟩, True.intro⟩, True.intro⟩, step72624⟩, True.intro⟩, step72625⟩, True.intro⟩, step72626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38346 : Forces 14 118 11 [1,7,0,0,4,9,0,0,10,6,0,3,2] [] Required := by
  refine priced 10000 [(208,p 0x6cd5a86ad26d528e614728f34618830c2),(625,p 0x6cd5a86ad25d524e610728f34518828c2),(209,p 0x366ad44d11ce60e728b1c318818c2),(208,p 0x739c18c6)] ?_
  decide +kernel

theorem step38347 : Forces 14 118 11 [1,7,0,0,4,9,0,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20661 : Forces 14 118 10 [1,7,0,0,4,9,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38342⟩, step38343⟩, True.intro⟩, True.intro⟩, step38344⟩, step38345⟩, step38346⟩, True.intro⟩, step38347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38348 : Forces 14 118 11 [1,7,0,0,4,0,9,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72627 : Forces 14 118 12 [1,7,10,0,4,0,9,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72628 : Forces 14 118 12 [1,7,10,11,4,0,9,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step119689 : Forces 14 118 13 [1,7,10,0,4,11,9,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119690 : Forces 14 118 13 [1,7,10,12,4,11,9,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step153715 : Forces 14 118 14 [1,7,10,0,4,11,9,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153716 : Forces 14 118 14 [1,7,10,13,4,11,9,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step170151 : Forces 14 118 15 [1,7,10,0,4,11,9,12,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170152 : Forces 14 118 15 [1,7,10,14,4,11,9,12,13,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step170153 : Forces 14 118 15 [1,7,10,0,4,11,9,12,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153717 : Forces 14 118 14 [1,7,10,0,4,11,9,12,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153718 : Forces 14 118 14 [1,7,10,0,4,11,9,12,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119691 : Forces 14 118 13 [1,7,10,0,4,11,9,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153717⟩, True.intro⟩, step153718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119692 : Forces 14 118 13 [1,7,10,0,4,11,9,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119693 : Forces 14 118 13 [1,7,10,0,4,11,9,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72629 : Forces 14 118 12 [1,7,10,0,4,11,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119691⟩, step119692⟩, True.intro⟩, step119693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119694 : Forces 14 118 13 [1,7,10,0,4,0,9,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119695 : Forces 14 118 13 [1,7,10,12,4,0,9,11,0,6,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step153719 : Forces 14 118 14 [1,7,10,0,4,12,9,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153720 : Forces 14 118 14 [1,7,10,13,4,12,9,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step170154 : Forces 14 118 15 [1,7,10,0,4,12,9,11,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170155 : Forces 14 118 15 [1,7,10,14,4,12,9,11,13,6,0,3,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step170156 : Forces 14 118 15 [1,7,10,0,4,12,9,11,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153721 : Forces 14 118 14 [1,7,10,0,4,12,9,11,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153722 : Forces 14 118 14 [1,7,10,0,4,12,9,11,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119696 : Forces 14 118 13 [1,7,10,0,4,12,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153721⟩, True.intro⟩, step153722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119697 : Forces 14 118 13 [1,7,10,0,4,0,9,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119698 : Forces 14 118 13 [1,7,10,0,4,0,9,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72630 : Forces 14 118 12 [1,7,10,0,4,0,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119695⟩, True.intro⟩, step119696⟩, True.intro⟩, True.intro⟩, step119697⟩, True.intro⟩, step119698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72631 : Forces 14 118 12 [1,7,10,0,4,0,9,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72632 : Forces 14 118 12 [1,7,10,0,4,0,9,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38349 : Forces 14 118 11 [1,7,10,0,4,0,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72628⟩, True.intro⟩, step72629⟩, True.intro⟩, step72630⟩, step72631⟩, True.intro⟩, step72632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38350 : Forces 14 118 11 [1,7,0,10,4,0,9,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(781,p 0x6cd5a8dae520e4c8314398834518828c2),(157,p 0x6cd5a8caa4a0e448314398834518828c2),(156,p 0x6cd5a8aa2420e3c7314318824318818c2)] ?_
  decide +kernel

theorem step72633 : Forces 14 118 12 [1,7,0,0,4,10,9,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step72634 : Forces 14 118 12 [1,7,11,0,4,10,9,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step72635 : Forces 14 118 12 [1,7,0,11,4,10,9,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(185,p 0x1b356a32a928388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step119699 : Forces 14 118 13 [1,7,0,0,4,10,9,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119700 : Forces 14 118 13 [1,7,12,0,4,10,9,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step119701 : Forces 14 118 13 [1,7,0,12,4,10,9,11,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119702 : Forces 14 118 13 [1,7,0,0,4,10,9,11,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step119703 : Forces 14 118 13 [1,7,0,0,4,10,9,11,0,6,12,3,2] [] Required := by
  refine collision 4 7 9 13 23 ?_
  decide +kernel

theorem step72636 : Forces 14 118 12 [1,7,0,0,4,10,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119700⟩, step119701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119702⟩, True.intro⟩, step119703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72637 : Forces 14 118 12 [1,7,0,0,4,10,9,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(741,p 0x366ad435692e520e250612828f34518828c2),(123,p 0x366ad435692a520e250610828f34518828c2),(247,p 0x6cd5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step72638 : Forces 14 118 12 [1,7,0,0,4,10,9,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38351 : Forces 14 118 11 [1,7,0,0,4,10,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72634⟩, step72635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72636⟩, step72637⟩, True.intro⟩, step72638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72639 : Forces 14 118 12 [1,7,0,0,4,0,9,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72640 : Forces 14 118 12 [1,7,11,0,4,0,9,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step72641 : Forces 14 118 12 [1,7,0,11,4,0,9,10,0,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step119704 : Forces 14 118 13 [1,7,0,0,4,11,9,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119705 : Forces 14 118 13 [1,7,12,0,4,11,9,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step119706 : Forces 14 118 13 [1,7,0,12,4,11,9,10,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119707 : Forces 14 118 13 [1,7,0,0,4,11,9,10,12,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad435691ab4113c618830c2),(555,p 0xd9ab50d1c318818c2)] ?_
  decide +kernel

theorem step119708 : Forces 14 118 13 [1,7,0,0,4,11,9,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step72642 : Forces 14 118 12 [1,7,0,0,4,11,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119705⟩, step119706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119707⟩, True.intro⟩, step119708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72643 : Forces 14 118 12 [1,7,0,0,4,0,9,10,11,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72644 : Forces 14 118 12 [1,7,0,0,4,0,9,10,0,6,11,3,2] [] Required := by
  refine priced 33 [(2,p 0xd96940a49c890628f2c518828c2),(1,p 0xa94940949c890628d2c418820c2),(2,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step38352 : Forces 14 118 11 [1,7,0,0,4,0,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72640⟩, step72641⟩, True.intro⟩, step72642⟩, True.intro⟩, True.intro⟩, step72643⟩, True.intro⟩, step72644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72645 : Forces 14 118 12 [1,7,0,0,4,0,9,0,10,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step119709 : Forces 14 118 13 [1,7,11,0,4,0,9,0,10,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119710 : Forces 14 118 13 [1,7,11,12,4,0,9,0,10,6,0,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step119711 : Forces 14 118 13 [1,7,11,0,4,12,9,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step119712 : Forces 14 118 13 [1,7,11,0,4,0,9,12,10,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119713 : Forces 14 118 13 [1,7,11,0,4,0,9,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step72646 : Forces 14 118 12 [1,7,11,0,4,0,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step119709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119710⟩, True.intro⟩, step119711⟩, True.intro⟩, step119712⟩, True.intro⟩, True.intro⟩, step119713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72647 : Forces 14 118 12 [1,7,0,11,4,0,9,0,10,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step72648 : Forces 14 118 12 [1,7,0,0,4,11,9,0,10,6,0,3,2] [] Required := by
  refine priced 9999 [(741,p 0x366ad435692e520e250612828f34518828c2),(123,p 0x366ad435692a520e250610828f34518828c2),(247,p 0x6cd5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step72649 : Forces 14 118 12 [1,7,0,0,4,0,9,11,10,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72650 : Forces 14 118 12 [1,7,0,0,4,0,9,0,10,6,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step38353 : Forces 14 118 11 [1,7,0,0,4,0,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step72645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72646⟩, step72647⟩, True.intro⟩, step72648⟩, True.intro⟩, step72649⟩, True.intro⟩, True.intro⟩, step72650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38354 : Forces 14 118 11 [1,7,0,0,4,0,9,0,0,6,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20662 : Forces 14 118 10 [1,7,0,0,4,0,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38349⟩, step38350⟩, True.intro⟩, step38351⟩, True.intro⟩, step38352⟩, step38353⟩, True.intro⟩, step38354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38355 : Forces 14 118 11 [1,7,0,0,4,0,0,9,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step72651 : Forces 14 118 12 [1,7,10,0,4,0,0,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72652 : Forces 14 118 12 [1,7,10,11,4,0,0,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119714 : Forces 14 118 13 [1,7,10,0,4,11,0,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119715 : Forces 14 118 13 [1,7,10,12,4,11,0,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153723 : Forces 14 118 14 [1,7,10,0,4,11,12,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153724 : Forces 14 118 14 [1,7,10,13,4,11,12,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step170157 : Forces 14 118 15 [1,7,10,0,4,11,12,9,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170158 : Forces 14 118 15 [1,7,10,14,4,11,12,9,13,6,0,3,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step170159 : Forces 14 118 15 [1,7,10,0,4,11,12,9,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153725 : Forces 14 118 14 [1,7,10,0,4,11,12,9,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153726 : Forces 14 118 14 [1,7,10,0,4,11,12,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119716 : Forces 14 118 13 [1,7,10,0,4,11,12,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153725⟩, True.intro⟩, step153726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119717 : Forces 14 118 13 [1,7,10,0,4,11,0,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119718 : Forces 14 118 13 [1,7,10,0,4,11,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72653 : Forces 14 118 12 [1,7,10,0,4,11,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119715⟩, True.intro⟩, True.intro⟩, step119716⟩, True.intro⟩, step119717⟩, True.intro⟩, step119718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119719 : Forces 14 118 13 [1,7,10,0,4,0,11,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119720 : Forces 14 118 13 [1,7,10,12,4,0,11,9,0,6,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step153727 : Forces 14 118 14 [1,7,10,0,4,12,11,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153728 : Forces 14 118 14 [1,7,10,13,4,12,11,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step170160 : Forces 14 118 15 [1,7,10,0,4,12,11,9,13,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step170161 : Forces 14 118 15 [1,7,10,14,4,12,11,9,13,6,0,3,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step170162 : Forces 14 118 15 [1,7,10,0,4,12,11,9,13,6,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153729 : Forces 14 118 14 [1,7,10,0,4,12,11,9,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step170160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153730 : Forces 14 118 14 [1,7,10,0,4,12,11,9,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119721 : Forces 14 118 13 [1,7,10,0,4,12,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153729⟩, True.intro⟩, step153730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119722 : Forces 14 118 13 [1,7,10,0,4,0,11,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119723 : Forces 14 118 13 [1,7,10,0,4,0,11,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72654 : Forces 14 118 12 [1,7,10,0,4,0,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119720⟩, True.intro⟩, step119721⟩, True.intro⟩, True.intro⟩, step119722⟩, True.intro⟩, step119723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72655 : Forces 14 118 12 [1,7,10,0,4,0,0,9,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72656 : Forces 14 118 12 [1,7,10,0,4,0,0,9,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38356 : Forces 14 118 11 [1,7,10,0,4,0,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72652⟩, True.intro⟩, step72653⟩, step72654⟩, True.intro⟩, step72655⟩, True.intro⟩, step72656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38357 : Forces 14 118 11 [1,7,0,10,4,0,0,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step72657 : Forces 14 118 12 [1,7,0,0,4,10,0,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119724 : Forces 14 118 13 [1,7,11,0,4,10,0,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119725 : Forces 14 118 13 [1,7,11,12,4,10,0,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153731 : Forces 14 118 14 [1,7,11,0,4,10,12,9,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153732 : Forces 14 118 14 [1,7,11,13,4,10,12,9,0,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step153733 : Forces 14 118 14 [1,7,11,0,4,10,12,9,13,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step153734 : Forces 14 118 14 [1,7,11,0,4,10,12,9,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119726 : Forces 14 118 13 [1,7,11,0,4,10,12,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153733⟩, True.intro⟩, step153734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119727 : Forces 14 118 13 [1,7,11,0,4,10,0,9,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step119728 : Forces 14 118 13 [1,7,11,0,4,10,0,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step72658 : Forces 14 118 12 [1,7,11,0,4,10,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119725⟩, True.intro⟩, True.intro⟩, step119726⟩, True.intro⟩, step119727⟩, True.intro⟩, step119728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72659 : Forces 14 118 12 [1,7,0,11,4,10,0,9,0,6,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x366ad46cb4a0a92730839439c834518828c2),(185,p 0x366ad464a4a0990730839439c834518828c2),(185,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step119729 : Forces 14 118 13 [1,7,0,0,4,10,11,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119730 : Forces 14 118 13 [1,7,12,0,4,10,11,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step119731 : Forces 14 118 13 [1,7,0,12,4,10,11,9,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119732 : Forces 14 118 13 [1,7,0,0,4,10,11,9,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step119733 : Forces 14 118 13 [1,7,0,0,4,10,11,9,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step72660 : Forces 14 118 12 [1,7,0,0,4,10,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119730⟩, step119731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119732⟩, True.intro⟩, step119733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72661 : Forces 14 118 12 [1,7,0,0,4,10,0,9,11,6,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72662 : Forces 14 118 12 [1,7,0,0,4,10,0,9,0,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38358 : Forces 14 118 11 [1,7,0,0,4,10,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72658⟩, step72659⟩, True.intro⟩, True.intro⟩, step72660⟩, True.intro⟩, step72661⟩, True.intro⟩, step72662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72663 : Forces 14 118 12 [1,7,0,0,4,0,10,9,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72664 : Forces 14 118 12 [1,7,11,0,4,0,10,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step72665 : Forces 14 118 12 [1,7,0,11,4,0,10,9,0,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step119734 : Forces 14 118 13 [1,7,0,0,4,11,10,9,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step119735 : Forces 14 118 13 [1,7,12,0,4,11,10,9,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step119736 : Forces 14 118 13 [1,7,0,12,4,11,10,9,0,6,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step119737 : Forces 14 118 13 [1,7,0,0,4,11,10,9,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step119738 : Forces 14 118 13 [1,7,0,0,4,11,10,9,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step72666 : Forces 14 118 12 [1,7,0,0,4,11,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119735⟩, step119736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119737⟩, True.intro⟩, step119738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72667 : Forces 14 118 12 [1,7,0,0,4,0,10,9,11,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72668 : Forces 14 118 12 [1,7,0,0,4,0,10,9,0,6,11,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a940a49c990628f2c518828c2),(454,p 0x5494a078c628b24318818c2),(455,p 0x4c94a078c628b24318818c2),(454,p 0x4c94a078c628b1c318818c2),(909,p 0x12948d18c51618c6)] ?_
  decide +kernel

theorem step38359 : Forces 14 118 11 [1,7,0,0,4,0,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72664⟩, step72665⟩, True.intro⟩, step72666⟩, True.intro⟩, True.intro⟩, step72667⟩, True.intro⟩, step72668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38360 : Forces 14 118 11 [1,7,0,0,4,0,0,9,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38361 : Forces 14 118 11 [1,7,0,0,4,0,0,9,0,6,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525282268c628b1c318818c2),(1,p 0x4a5244d18c51618c6)] ?_
  decide +kernel

theorem step20663 : Forces 14 118 10 [1,7,0,0,4,0,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38356⟩, step38357⟩, True.intro⟩, step38358⟩, step38359⟩, True.intro⟩, step38360⟩, True.intro⟩, step38361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20664 : Forces 14 118 10 [1,7,0,0,4,0,0,0,9,6,0,3,2] [] Required := by
  refine priced 10004 [(366,p 0xd9ab50d5a4caa992628f34518828c2),(488,p 0xd9ab50d5a4baa990628f34518828c2),(122,p 0xd9ab50d5a4aa688e628d2c318818c2),(365,p 0x3c631818c6)] ?_
  decide +kernel

theorem step20665 : Forces 14 118 10 [1,7,0,0,4,0,0,0,0,6,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
