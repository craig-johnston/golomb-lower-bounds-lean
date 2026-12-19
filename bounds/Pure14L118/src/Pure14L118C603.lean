import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34474 : Forces 14 118 11 [1,4,0,0,0,3,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34475 : Forces 14 118 11 [1,4,10,0,0,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step65786 : Forces 14 118 12 [1,4,0,10,0,3,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65787 : Forces 14 118 12 [1,4,11,10,0,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65788 : Forces 14 118 12 [1,4,0,10,11,3,0,7,0,0,9,6,2] [] Required := by
  refine priced 10003 [(132,p 0x1b6cd4a0a94730939441c834618830c2),(526,p 0x1b6cc4a0a92730939441c834618830c2),(263,p 0xdaa4a5044839839ca24418820c2),(132,p 0xcaa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step65789 : Forces 14 118 12 [1,4,0,10,0,3,11,7,0,0,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step112596 : Forces 14 118 13 [1,4,0,10,0,3,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112597 : Forces 14 118 13 [1,4,12,10,0,3,0,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112598 : Forces 14 118 13 [1,4,0,10,12,3,0,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112599 : Forces 14 118 13 [1,4,0,10,0,3,12,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112600 : Forces 14 118 13 [1,4,0,10,0,3,0,7,11,12,9,6,2] [] Required := by
  refine priced 4999 [(139,p 0x1528e626414834618830c2),(46,p 0x1324e622394834618830c2),(463,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step65790 : Forces 14 118 12 [1,4,0,10,0,3,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step112596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112597⟩, True.intro⟩, step112598⟩, True.intro⟩, step112599⟩, True.intro⟩, True.intro⟩, step112600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65791 : Forces 14 118 12 [1,4,0,10,0,3,0,7,0,11,9,6,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(238,p 0xb94941324e622394824418820c2),(953,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34476 : Forces 14 118 11 [1,4,0,10,0,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step65786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65787⟩, True.intro⟩, step65788⟩, True.intro⟩, step65789⟩, True.intro⟩, step65790⟩, step65791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65792 : Forces 14 118 12 [1,4,0,0,10,3,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step65793 : Forces 14 118 12 [1,4,11,0,10,3,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65794 : Forces 14 118 12 [1,4,0,11,10,3,0,7,0,0,9,6,2] [] Required := by
  refine priced 10003 [(132,p 0x1b6cd4a0a94730939441c834618830c2),(526,p 0x1b6cc4a0a92730939441c834618830c2),(263,p 0xdaa4a5044839839ca24418820c2),(132,p 0xcaa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step65795 : Forces 14 118 12 [1,4,0,0,10,3,11,7,0,0,9,6,2] [] Required := by
  refine priced 9998 [(86,p 0x1b6cd4a05a4e29261492913c618830c2),(345,p 0x1b6cb4a0524e25261292913c618830c2),(86,p 0x1b6cb4a0524e252612929134618830c2),(86,p 0x32a92940d1c318818c2),(1035,p 0x2ea92940b1c318818c2)] ?_
  decide +kernel

theorem step65796 : Forces 14 118 12 [1,4,0,0,10,3,0,7,11,0,9,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step112601 : Forces 14 118 13 [1,4,0,0,10,3,0,7,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112602 : Forces 14 118 13 [1,4,12,0,10,3,0,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112603 : Forces 14 118 13 [1,4,0,12,10,3,0,7,0,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd4a0a92730839441c834618830c2),(1,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step112604 : Forces 14 118 13 [1,4,0,0,10,3,12,7,0,11,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112605 : Forces 14 118 13 [1,4,0,0,10,3,0,7,12,11,9,6,2] [] Required := by
  refine priced 9999 [(645,p 0x1528e612728f34618830c2),(323,p 0x1120e60e728d24318818c2),(322,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step65797 : Forces 14 118 12 [1,4,0,0,10,3,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step112601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112602⟩, step112603⟩, True.intro⟩, True.intro⟩, step112604⟩, True.intro⟩, step112605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34477 : Forces 14 118 11 [1,4,0,0,10,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step65792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65793⟩, step65794⟩, True.intro⟩, True.intro⟩, step65795⟩, True.intro⟩, step65796⟩, step65797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34478 : Forces 14 118 11 [1,4,0,0,0,3,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step34479 : Forces 14 118 11 [1,4,0,0,0,3,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step34480 : Forces 14 118 11 [1,4,0,0,0,3,0,7,0,10,9,6,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18346 : Forces 14 118 10 [1,4,0,0,0,3,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step34474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34475⟩, step34476⟩, step34477⟩, True.intro⟩, step34478⟩, True.intro⟩, step34479⟩, step34480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18347 : Forces 14 118 10 [1,4,0,0,0,3,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34481 : Forces 14 118 11 [1,4,9,0,0,3,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step34482 : Forces 14 118 11 [1,4,9,10,0,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step34483 : Forces 14 118 11 [1,4,9,0,10,3,0,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step34484 : Forces 14 118 11 [1,4,9,0,0,3,10,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step65798 : Forces 14 118 12 [1,4,9,0,0,3,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step65799 : Forces 14 118 12 [1,4,9,11,0,3,0,10,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65800 : Forces 14 118 12 [1,4,9,0,11,3,0,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65801 : Forces 14 118 12 [1,4,9,0,0,3,11,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112606 : Forces 14 118 13 [1,4,9,0,0,3,0,10,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112607 : Forces 14 118 13 [1,4,9,12,0,3,0,10,7,11,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(666,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step112608 : Forces 14 118 13 [1,4,9,0,12,3,0,10,7,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step112609 : Forces 14 118 13 [1,4,9,0,0,3,12,10,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step112610 : Forces 14 118 13 [1,4,9,0,0,3,0,10,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step65802 : Forces 14 118 12 [1,4,9,0,0,3,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step112606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112607⟩, step112608⟩, True.intro⟩, step112609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65803 : Forces 14 118 12 [1,4,9,0,0,3,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step34485 : Forces 14 118 11 [1,4,9,0,0,3,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65799⟩, step65800⟩, True.intro⟩, step65801⟩, True.intro⟩, True.intro⟩, step65802⟩, step65803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65804 : Forces 14 118 12 [1,4,9,0,0,3,0,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step65805 : Forces 14 118 12 [1,4,9,11,0,3,0,0,7,10,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435692ea9473111ca40c51862883142),(277,p 0xd96b513447398314a),(834,p 0x1ab593447398314a),(277,p 0x1ab5933c7398314a)] ?_
  decide +kernel

theorem step65806 : Forces 14 118 12 [1,4,9,0,11,3,0,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step65807 : Forces 14 118 12 [1,4,9,0,0,3,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step112611 : Forces 14 118 13 [1,4,9,0,0,3,0,11,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step112612 : Forces 14 118 13 [1,4,9,12,0,3,0,11,7,10,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(666,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step112613 : Forces 14 118 13 [1,4,9,0,12,3,0,11,7,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a94730939478c41862083102),(3,p 0x62d63c73982108),(1,p 0x5ad63c73982108),(3,p 0xb5ac2108)] ?_
  decide +kernel

theorem step112614 : Forces 14 118 13 [1,4,9,0,0,3,12,11,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step112615 : Forces 14 118 13 [1,4,9,0,0,3,0,11,7,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step65808 : Forces 14 118 12 [1,4,9,0,0,3,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step112611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112612⟩, step112613⟩, True.intro⟩, step112614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65809 : Forces 14 118 12 [1,4,9,0,0,3,0,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34486 : Forces 14 118 11 [1,4,9,0,0,3,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step65804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65805⟩, step65806⟩, True.intro⟩, step65807⟩, step65808⟩, True.intro⟩, True.intro⟩, step65809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34487 : Forces 14 118 11 [1,4,9,0,0,3,0,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a52924cf1ce61a48841842082102),(3333,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step18348 : Forces 14 118 10 [1,4,9,0,0,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step34481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34482⟩, step34483⟩, True.intro⟩, step34484⟩, step34485⟩, True.intro⟩, step34486⟩, step34487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34488 : Forces 14 118 11 [1,4,0,9,0,3,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step34489 : Forces 14 118 11 [1,4,10,9,0,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 9997 [(526,p 0x6db35492ea9473111ca40c51862883142),(1053,p 0x36a94a493447398314a),(526,p 0x36a94a4933c7398314a)] ?_
  decide +kernel

theorem step34490 : Forces 14 118 11 [1,4,0,9,10,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 119 [(1,p 0x6db354932a94730939449c83c718838c2),(2,p 0x6db35492ea92730939441c834618830c2),(6,p 0x6db35492ea92730839439c834518828c2),(2,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step65810 : Forces 14 118 12 [1,4,0,9,0,3,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112616 : Forces 14 118 13 [1,4,11,9,0,3,10,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step112617 : Forces 14 118 13 [1,4,11,9,12,3,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step112618 : Forces 14 118 13 [1,4,11,9,0,3,10,12,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step112619 : Forces 14 118 13 [1,4,11,9,0,3,10,0,7,12,0,6,2] [] Required := by
  refine priced 10002 [(235,p 0x1b356a1ab49529071483111ca40c51862883142),(236,p 0x1b356a1ab495290712830f1ca40c51862883142),(823,p 0x366ad42d692a4a0e25061e3148)] ?_
  decide +kernel

theorem step112620 : Forces 14 118 13 [1,4,11,9,0,3,10,0,7,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step65811 : Forces 14 118 12 [1,4,11,9,0,3,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step112616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112617⟩, True.intro⟩, True.intro⟩, step112618⟩, True.intro⟩, step112619⟩, step112620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65812 : Forces 14 118 12 [1,4,0,9,11,3,10,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(53,p 0x36d9aa49729071483094144a083c718838c2),(210,p 0x36d9aa49729071483094144a083c618830c2),(53,p 0x36d9aa497290712830941442083c618830c2),(526,p 0x1b6cd524b948389418420a34518828c2),(53,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step65813 : Forces 14 118 12 [1,4,0,9,0,3,10,11,7,0,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x36d9aa48c520528e29462649483c618830c2),(6,p 0xdb65a9229481e394824418820c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65814 : Forces 14 118 12 [1,4,0,9,0,3,10,0,7,11,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step112621 : Forces 14 118 13 [1,4,0,9,0,3,10,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112622 : Forces 14 118 13 [1,4,12,9,0,3,10,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112623 : Forces 14 118 13 [1,4,0,9,12,3,10,0,7,0,11,6,2] [] Required := by
  refine priced 10000 [(465,p 0xd9aa4972907148309414420834618830c2),(233,p 0x6cd524b9283894184a0a34618830c2),(232,p 0x366a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step112624 : Forces 14 118 13 [1,4,0,9,0,3,10,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step112625 : Forces 14 118 13 [1,4,0,9,0,3,10,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step65815 : Forces 14 118 12 [1,4,0,9,0,3,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step112621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112622⟩, True.intro⟩, step112623⟩, True.intro⟩, True.intro⟩, step112624⟩, True.intro⟩, step112625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34491 : Forces 14 118 11 [1,4,0,9,0,3,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65811⟩, True.intro⟩, step65812⟩, True.intro⟩, True.intro⟩, step65813⟩, True.intro⟩, step65814⟩, step65815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65816 : Forces 14 118 12 [1,4,0,9,0,3,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65817 : Forces 14 118 12 [1,4,11,9,0,3,0,10,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65818 : Forces 14 118 12 [1,4,0,9,11,3,0,10,7,0,0,6,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step65819 : Forces 14 118 12 [1,4,0,9,0,3,11,10,7,0,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65820 : Forces 14 118 12 [1,4,0,9,0,3,0,10,7,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step65821 : Forces 14 118 12 [1,4,0,9,0,3,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step34492 : Forces 14 118 11 [1,4,0,9,0,3,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65817⟩, True.intro⟩, step65818⟩, True.intro⟩, step65819⟩, True.intro⟩, True.intro⟩, step65820⟩, step65821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34493 : Forces 14 118 11 [1,4,0,9,0,3,0,0,7,10,0,6,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step65822 : Forces 14 118 12 [1,4,0,9,0,3,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65823 : Forces 14 118 12 [1,4,11,9,0,3,0,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65824 : Forces 14 118 12 [1,4,0,9,11,3,0,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(278,p 0x1b354936a94730939441c834618830c2),(139,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(556,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step112626 : Forces 14 118 13 [1,4,0,9,0,3,11,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112627 : Forces 14 118 13 [1,4,12,9,0,3,11,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step112628 : Forces 14 118 13 [1,4,0,9,12,3,11,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(465,p 0xd9aa4972907148309414420834618830c2),(233,p 0x6cd524b9283894184a0a34618830c2),(232,p 0x366a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step150237 : Forces 14 118 14 [1,4,0,9,0,3,11,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150238 : Forces 14 118 14 [1,4,13,9,0,3,11,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150239 : Forces 14 118 14 [1,4,0,9,13,3,11,12,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step150240 : Forces 14 118 14 [1,4,0,9,0,3,11,12,7,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112629 : Forces 14 118 13 [1,4,0,9,0,3,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150238⟩, True.intro⟩, step150239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112630 : Forces 14 118 13 [1,4,0,9,0,3,11,0,7,12,10,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step65825 : Forces 14 118 12 [1,4,0,9,0,3,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step112626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112627⟩, True.intro⟩, step112628⟩, True.intro⟩, True.intro⟩, step112629⟩, True.intro⟩, step112630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65826 : Forces 14 118 12 [1,4,0,9,0,3,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65827 : Forces 14 118 12 [1,4,0,9,0,3,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step34494 : Forces 14 118 11 [1,4,0,9,0,3,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step65822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65823⟩, True.intro⟩, step65824⟩, True.intro⟩, step65825⟩, step65826⟩, True.intro⟩, step65827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18349 : Forces 14 118 10 [1,4,0,9,0,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step34488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34489⟩, True.intro⟩, step34490⟩, True.intro⟩, step34491⟩, step34492⟩, True.intro⟩, step34493⟩, step34494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34495 : Forces 14 118 11 [1,4,0,0,9,3,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step34496 : Forces 14 118 11 [1,4,10,0,9,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x6db35492ea94730939478c41862083102),(715,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step34497 : Forces 14 118 11 [1,4,0,10,9,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 119 [(1,p 0x6db354932a94730939449c83c718838c2),(2,p 0x6db35492ea92730939441c834618830c2),(6,p 0x6db35492ea92730839439c834518828c2),(2,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step34498 : Forces 14 118 11 [1,4,0,0,9,3,10,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35492e520e290612828f34618830c2),(666,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step34499 : Forces 14 118 11 [1,4,0,0,9,3,0,10,7,0,0,6,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34500 : Forces 14 118 11 [1,4,0,0,9,3,0,0,7,10,0,6,2] [] Required := by
  refine priced 10004 [(345,p 0x6cd5a86ad26d528e612728f34618830c2),(345,p 0x6cd5a86ad25d528e612728f34618830c2),(115,p 0x6cd5a86ad255320e60e728d24418820c2),(344,p 0x365ad444f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step65828 : Forces 14 118 12 [1,4,0,0,9,3,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step65829 : Forces 14 118 12 [1,4,11,0,9,3,0,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65830 : Forces 14 118 12 [1,4,0,11,9,3,0,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(278,p 0x1b354936a94730939441c834618830c2),(139,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(556,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step150241 : Forces 14 118 14 [1,4,0,0,9,3,11,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150242 : Forces 14 118 14 [1,4,13,0,9,3,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150243 : Forces 14 118 14 [1,4,0,13,9,3,11,0,7,0,10,6,2] [] Required := by
  refine priced 10002 [(222,p 0xd9aa497290714830941442083c618830c2),(222,p 0x6cd524b94838a4184a0a3c618830c2),(223,p 0x6cd524b94838a4184a0a34618830c2),(222,p 0x6cd524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step150244 : Forces 14 118 14 [1,4,0,0,9,3,11,13,7,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step150245 : Forces 14 118 14 [1,4,0,0,9,3,11,0,7,13,10,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step112631 : Forces 14 118 13 [1,4,0,0,9,3,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150242⟩, step150243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150244⟩, True.intro⟩, step150245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65831 : Forces 14 118 12 [1,4,0,0,9,3,11,0,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step112631
  decide +kernel

theorem step65832 : Forces 14 118 12 [1,4,0,0,9,3,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65833 : Forces 14 118 12 [1,4,0,0,9,3,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step34501 : Forces 14 118 11 [1,4,0,0,9,3,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step65828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65829⟩, step65830⟩, True.intro⟩, True.intro⟩, step65831⟩, step65832⟩, True.intro⟩, step65833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18350 : Forces 14 118 10 [1,4,0,0,9,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step34495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34496⟩, step34497⟩, True.intro⟩, True.intro⟩, step34498⟩, step34499⟩, True.intro⟩, step34500⟩, step34501⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
