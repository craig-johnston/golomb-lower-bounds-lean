import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33487 : Forces 13 101 9 [1,3,0,0,0,6,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72022 : Forces 13 101 10 [1,3,8,0,0,6,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step72023 : Forces 13 101 10 [1,3,8,9,0,6,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130603 : Forces 13 101 11 [1,3,8,0,9,6,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130604 : Forces 13 101 11 [1,3,8,10,9,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373804 : Forces 13 101 14 [1,3,8,0,9,6,10,7,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373805 : Forces 13 101 14 [1,3,8,13,9,6,10,7,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step373806 : Forces 13 101 14 [1,3,8,0,9,6,10,7,13,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step373807 : Forces 13 101 14 [1,3,8,0,9,6,10,7,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296556 : Forces 13 101 13 [1,3,8,0,9,6,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step373804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373806⟩, True.intro⟩, step373807⟩, True.intro⟩
  decide +kernel

theorem step205558 : Forces 13 101 12 [1,3,8,0,9,6,10,7,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296556
  decide +kernel

theorem step130605 : Forces 13 101 11 [1,3,8,0,9,6,10,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205558
  decide +kernel

theorem step130606 : Forces 13 101 11 [1,3,8,0,9,6,0,7,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130607 : Forces 13 101 11 [1,3,8,0,9,6,0,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72024 : Forces 13 101 10 [1,3,8,0,9,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130604⟩, True.intro⟩, True.intro⟩, step130605⟩, True.intro⟩, step130606⟩, True.intro⟩, step130607⟩, True.intro⟩
  decide +kernel

theorem step130608 : Forces 13 101 11 [1,3,8,0,0,6,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262278a41852082902),(1,p 0x19316a324a5025271e68841842082102),(1,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step130609 : Forces 13 101 11 [1,3,8,10,0,6,9,7,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step130610 : Forces 13 101 11 [1,3,8,0,10,6,9,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130611 : Forces 13 101 11 [1,3,8,0,0,6,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130612 : Forces 13 101 11 [1,3,8,0,0,6,9,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72025 : Forces 13 101 10 [1,3,8,0,0,6,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130609⟩, step130610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130611⟩, True.intro⟩, step130612⟩, True.intro⟩
  decide +kernel

theorem step72026 : Forces 13 101 10 [1,3,8,0,0,6,0,7,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step72027 : Forces 13 101 10 [1,3,8,0,0,6,0,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33488 : Forces 13 101 9 [1,3,8,0,0,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72023⟩, step72024⟩, True.intro⟩, step72025⟩, True.intro⟩, step72026⟩, True.intro⟩, step72027⟩, True.intro⟩
  decide +kernel

theorem step72028 : Forces 13 101 10 [1,3,0,8,0,6,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72029 : Forces 13 101 10 [1,3,9,8,0,6,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130613 : Forces 13 101 11 [1,3,0,8,9,6,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130614 : Forces 13 101 11 [1,3,10,8,9,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step130615 : Forces 13 101 11 [1,3,0,8,9,6,10,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130616 : Forces 13 101 11 [1,3,0,8,9,6,0,7,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130617 : Forces 13 101 11 [1,3,0,8,9,6,0,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72030 : Forces 13 101 10 [1,3,0,8,9,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130615⟩, True.intro⟩, step130616⟩, True.intro⟩, step130617⟩, True.intro⟩
  decide +kernel

theorem step130618 : Forces 13 101 11 [1,3,0,8,0,6,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130619 : Forces 13 101 11 [1,3,10,8,0,6,9,7,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step130620 : Forces 13 101 11 [1,3,0,8,10,6,9,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130621 : Forces 13 101 11 [1,3,0,8,0,6,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130622 : Forces 13 101 11 [1,3,0,8,0,6,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72031 : Forces 13 101 10 [1,3,0,8,0,6,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130619⟩, True.intro⟩, step130620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130621⟩, True.intro⟩, step130622⟩, True.intro⟩
  decide +kernel

theorem step72032 : Forces 13 101 10 [1,3,0,8,0,6,0,7,9,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step130623 : Forces 13 101 11 [1,3,0,8,0,6,0,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130624 : Forces 13 101 11 [1,3,10,8,0,6,0,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130625 : Forces 13 101 11 [1,3,0,8,10,6,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130626 : Forces 13 101 11 [1,3,0,8,0,6,10,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130627 : Forces 13 101 11 [1,3,0,8,0,6,0,7,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step72033 : Forces 13 101 10 [1,3,0,8,0,6,0,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130624⟩, True.intro⟩, step130625⟩, True.intro⟩, step130626⟩, True.intro⟩, step130627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33489 : Forces 13 101 9 [1,3,0,8,0,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72029⟩, True.intro⟩, step72030⟩, True.intro⟩, step72031⟩, True.intro⟩, step72032⟩, True.intro⟩, step72033⟩, True.intro⟩
  decide +kernel

theorem step72034 : Forces 13 101 10 [1,3,0,0,8,6,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step130628 : Forces 13 101 11 [1,3,9,0,8,6,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130629 : Forces 13 101 11 [1,3,9,10,8,6,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step205559 : Forces 13 101 12 [1,3,9,0,8,6,10,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205560 : Forces 13 101 12 [1,3,9,11,8,6,10,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step205561 : Forces 13 101 12 [1,3,9,0,8,6,10,7,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205562 : Forces 13 101 12 [1,3,9,0,8,6,10,7,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130630 : Forces 13 101 11 [1,3,9,0,8,6,10,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205561⟩, True.intro⟩, step205562⟩, True.intro⟩
  decide +kernel

theorem step130631 : Forces 13 101 11 [1,3,9,0,8,6,0,7,10,5,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a94730839468c41862083102),(740,p 0x3262d44473982108),(371,p 0xc96b50739c2108)] ?_
  decide +kernel

theorem step130632 : Forces 13 101 11 [1,3,9,0,8,6,0,7,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72035 : Forces 13 101 10 [1,3,9,0,8,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130629⟩, True.intro⟩, True.intro⟩, step130630⟩, True.intro⟩, step130631⟩, True.intro⟩, step130632⟩, True.intro⟩
  decide +kernel

theorem step130633 : Forces 13 101 11 [1,3,0,9,8,6,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130634 : Forces 13 101 11 [1,3,10,9,8,6,0,7,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step130635 : Forces 13 101 11 [1,3,0,9,8,6,10,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130636 : Forces 13 101 11 [1,3,0,9,8,6,0,7,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130637 : Forces 13 101 11 [1,3,0,9,8,6,0,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72036 : Forces 13 101 10 [1,3,0,9,8,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130635⟩, True.intro⟩, step130636⟩, True.intro⟩, step130637⟩, True.intro⟩
  decide +kernel

theorem step130638 : Forces 13 101 11 [1,3,0,0,8,6,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130639 : Forces 13 101 11 [1,3,10,0,8,6,9,7,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205563 : Forces 13 101 12 [1,3,0,10,8,6,9,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205564 : Forces 13 101 12 [1,3,11,10,8,6,9,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205565 : Forces 13 101 12 [1,3,0,10,8,6,9,7,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205566 : Forces 13 101 12 [1,3,0,10,8,6,9,7,0,5,11,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step130640 : Forces 13 101 11 [1,3,0,10,8,6,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205565⟩, True.intro⟩, step205566⟩, True.intro⟩
  decide +kernel

theorem step130641 : Forces 13 101 11 [1,3,0,0,8,6,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130642 : Forces 13 101 11 [1,3,0,0,8,6,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72037 : Forces 13 101 10 [1,3,0,0,8,6,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130639⟩, step130640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130641⟩, True.intro⟩, step130642⟩, True.intro⟩
  decide +kernel

theorem step72038 : Forces 13 101 10 [1,3,0,0,8,6,0,7,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step72039 : Forces 13 101 10 [1,3,0,0,8,6,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33490 : Forces 13 101 9 [1,3,0,0,8,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72035⟩, step72036⟩, True.intro⟩, True.intro⟩, step72037⟩, True.intro⟩, step72038⟩, True.intro⟩, step72039⟩, True.intro⟩
  decide +kernel

theorem step72040 : Forces 13 101 10 [1,3,0,0,0,6,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72041 : Forces 13 101 10 [1,3,9,0,0,6,8,7,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step130643 : Forces 13 101 11 [1,3,0,9,0,6,8,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130644 : Forces 13 101 11 [1,3,10,9,0,6,8,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step205567 : Forces 13 101 12 [1,3,0,9,10,6,8,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205568 : Forces 13 101 12 [1,3,11,9,10,6,8,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205569 : Forces 13 101 12 [1,3,0,9,10,6,8,7,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205570 : Forces 13 101 12 [1,3,0,9,10,6,8,7,0,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step130645 : Forces 13 101 11 [1,3,0,9,10,6,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205569⟩, True.intro⟩, step205570⟩, True.intro⟩
  decide +kernel

theorem step130646 : Forces 13 101 11 [1,3,0,9,0,6,8,7,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130647 : Forces 13 101 11 [1,3,0,9,0,6,8,7,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72042 : Forces 13 101 10 [1,3,0,9,0,6,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130644⟩, True.intro⟩, step130645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130646⟩, True.intro⟩, step130647⟩, True.intro⟩
  decide +kernel

theorem step72043 : Forces 13 101 10 [1,3,0,0,9,6,8,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72044 : Forces 13 101 10 [1,3,0,0,0,6,8,7,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step72045 : Forces 13 101 10 [1,3,0,0,0,6,8,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33491 : Forces 13 101 9 [1,3,0,0,0,6,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72041⟩, step72042⟩, step72043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72044⟩, True.intro⟩, step72045⟩, True.intro⟩
  decide +kernel

theorem step33492 : Forces 13 101 9 [1,3,0,0,0,6,0,7,8,5,0,2] [] Required := by
  refine priced 10001 [(417,p 0x64c5a862d231682a49cc44d34518828c2),(416,p 0x64c5a862d231682a49cc44d2c418820c2),(417,p 0x64c5a862d231682641cc3cd2c418820c2)] ?_
  decide +kernel

theorem step72046 : Forces 13 101 10 [1,3,0,0,0,6,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72047 : Forces 13 101 10 [1,3,9,0,0,6,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205571 : Forces 13 101 12 [1,3,0,9,0,6,0,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205572 : Forces 13 101 12 [1,3,11,9,0,6,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296557 : Forces 13 101 13 [1,3,0,9,11,6,0,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296558 : Forces 13 101 13 [1,3,12,9,11,6,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416452 : Forces 13 101 15 [1,3,0,9,11,6,12,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416453 : Forces 13 101 15 [1,3,14,9,11,6,12,7,0,5,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step416454 : Forces 13 101 15 [1,3,0,9,11,6,12,7,14,5,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step373808 : Forces 13 101 14 [1,3,0,9,11,6,12,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step416452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296559 : Forces 13 101 13 [1,3,0,9,11,6,12,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373808
  decide +kernel

theorem step296560 : Forces 13 101 13 [1,3,0,9,11,6,0,7,12,5,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205573 : Forces 13 101 12 [1,3,0,9,11,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296559⟩, True.intro⟩, step296560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296561 : Forces 13 101 13 [1,3,0,9,0,6,11,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296562 : Forces 13 101 13 [1,3,12,9,0,6,11,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296563 : Forces 13 101 13 [1,3,0,9,12,6,11,7,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296564 : Forces 13 101 13 [1,3,0,9,0,6,11,7,12,5,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step205574 : Forces 13 101 12 [1,3,0,9,0,6,11,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step296561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296562⟩, True.intro⟩, step296563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205575 : Forces 13 101 12 [1,3,0,9,0,6,0,7,11,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step130648 : Forces 13 101 11 [1,3,0,9,0,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step205571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205572⟩, True.intro⟩, step205573⟩, True.intro⟩, step205574⟩, True.intro⟩, step205575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72048 : Forces 13 101 10 [1,3,0,9,0,6,0,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130648
  decide +kernel

theorem step72049 : Forces 13 101 10 [1,3,0,0,9,6,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step72050 : Forces 13 101 10 [1,3,0,0,0,6,9,7,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step72051 : Forces 13 101 10 [1,3,0,0,0,6,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33493 : Forces 13 101 9 [1,3,0,0,0,6,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step72046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72047⟩, step72048⟩, step72049⟩, True.intro⟩, step72050⟩, True.intro⟩, step72051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14728 : Forces 13 101 8 [1,3,0,0,0,6,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33488⟩, step33489⟩, step33490⟩, True.intro⟩, step33491⟩, True.intro⟩, step33492⟩, True.intro⟩, step33493⟩, True.intro⟩
  decide +kernel

theorem step33494 : Forces 13 101 9 [1,3,0,0,0,6,0,0,7,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33495 : Forces 13 101 9 [1,3,8,0,0,6,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step72052 : Forces 13 101 10 [1,3,0,8,0,6,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72053 : Forces 13 101 10 [1,3,9,8,0,6,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130649 : Forces 13 101 11 [1,3,0,8,9,6,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130650 : Forces 13 101 11 [1,3,10,8,9,6,0,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step205576 : Forces 13 101 12 [1,3,0,8,9,6,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205577 : Forces 13 101 12 [1,3,11,8,9,6,10,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step205578 : Forces 13 101 12 [1,3,0,8,9,6,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205579 : Forces 13 101 12 [1,3,0,8,9,6,10,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130651 : Forces 13 101 11 [1,3,0,8,9,6,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205578⟩, True.intro⟩, True.intro⟩, step205579⟩, True.intro⟩
  decide +kernel

theorem step130652 : Forces 13 101 11 [1,3,0,8,9,6,0,10,7,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130653 : Forces 13 101 11 [1,3,0,8,9,6,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72054 : Forces 13 101 10 [1,3,0,8,9,6,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130651⟩, step130652⟩, True.intro⟩, True.intro⟩, step130653⟩, True.intro⟩
  decide +kernel

theorem step72055 : Forces 13 101 10 [1,3,0,8,0,6,9,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step72056 : Forces 13 101 10 [1,3,0,8,0,6,0,9,7,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step72057 : Forces 13 101 10 [1,3,0,8,0,6,0,0,7,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x55320e61e314824418820c2),(1,p 0x5511ce61a314824318818c2),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step33496 : Forces 13 101 9 [1,3,0,8,0,6,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72053⟩, True.intro⟩, step72054⟩, True.intro⟩, step72055⟩, step72056⟩, True.intro⟩, True.intro⟩, step72057⟩, True.intro⟩
  decide +kernel

theorem step72058 : Forces 13 101 10 [1,3,0,0,8,6,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step72059 : Forces 13 101 10 [1,3,9,0,8,6,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130654 : Forces 13 101 11 [1,3,0,9,8,6,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130655 : Forces 13 101 11 [1,3,10,9,8,6,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205580 : Forces 13 101 12 [1,3,0,9,8,6,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205581 : Forces 13 101 12 [1,3,11,9,8,6,10,0,7,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205582 : Forces 13 101 12 [1,3,0,9,8,6,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205583 : Forces 13 101 12 [1,3,0,9,8,6,10,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130656 : Forces 13 101 11 [1,3,0,9,8,6,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205582⟩, True.intro⟩, True.intro⟩, step205583⟩, True.intro⟩
  decide +kernel

theorem step130657 : Forces 13 101 11 [1,3,0,9,8,6,0,10,7,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130658 : Forces 13 101 11 [1,3,0,9,8,6,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72060 : Forces 13 101 10 [1,3,0,9,8,6,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130656⟩, step130657⟩, True.intro⟩, True.intro⟩, step130658⟩, True.intro⟩
  decide +kernel

theorem step130659 : Forces 13 101 11 [1,3,0,0,8,6,9,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130660 : Forces 13 101 11 [1,3,10,0,8,6,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205584 : Forces 13 101 12 [1,3,0,10,8,6,9,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205585 : Forces 13 101 12 [1,3,11,10,8,6,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205586 : Forces 13 101 12 [1,3,0,10,8,6,9,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205587 : Forces 13 101 12 [1,3,0,10,8,6,9,0,7,5,11,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step130661 : Forces 13 101 11 [1,3,0,10,8,6,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205586⟩, True.intro⟩, True.intro⟩, step205587⟩, True.intro⟩
  decide +kernel

theorem step130662 : Forces 13 101 11 [1,3,0,0,8,6,9,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130663 : Forces 13 101 11 [1,3,0,0,8,6,9,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72061 : Forces 13 101 10 [1,3,0,0,8,6,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130660⟩, step130661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130662⟩, True.intro⟩, True.intro⟩, step130663⟩, True.intro⟩
  decide +kernel

theorem step130664 : Forces 13 101 11 [1,3,0,0,8,6,0,9,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step130665 : Forces 13 101 11 [1,3,10,0,8,6,0,9,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step130666 : Forces 13 101 11 [1,3,0,10,8,6,0,9,7,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step130667 : Forces 13 101 11 [1,3,0,0,8,6,10,9,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step130668 : Forces 13 101 11 [1,3,0,0,8,6,0,9,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72062 : Forces 13 101 10 [1,3,0,0,8,6,0,9,7,5,0,2] [] Required := by
  refine splitGap ?_ step130664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130665⟩, step130666⟩, True.intro⟩, True.intro⟩, step130667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130668⟩, True.intro⟩
  decide +kernel

theorem step72063 : Forces 13 101 10 [1,3,0,0,8,6,0,0,7,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33497 : Forces 13 101 9 [1,3,0,0,8,6,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72059⟩, step72060⟩, True.intro⟩, True.intro⟩, step72061⟩, step72062⟩, True.intro⟩, True.intro⟩, step72063⟩, True.intro⟩
  decide +kernel

theorem step72064 : Forces 13 101 10 [1,3,0,0,0,6,8,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step72065 : Forces 13 101 10 [1,3,9,0,0,6,8,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step72066 : Forces 13 101 10 [1,3,0,9,0,6,8,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130669 : Forces 13 101 11 [1,3,0,0,9,6,8,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130670 : Forces 13 101 11 [1,3,10,0,9,6,8,0,7,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step205588 : Forces 13 101 12 [1,3,0,10,9,6,8,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205589 : Forces 13 101 12 [1,3,11,10,9,6,8,0,7,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step205590 : Forces 13 101 12 [1,3,0,10,9,6,8,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205591 : Forces 13 101 12 [1,3,0,10,9,6,8,0,7,5,11,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step130671 : Forces 13 101 11 [1,3,0,10,9,6,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205590⟩, True.intro⟩, True.intro⟩, step205591⟩, True.intro⟩
  decide +kernel

theorem step130672 : Forces 13 101 11 [1,3,0,0,9,6,8,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130673 : Forces 13 101 11 [1,3,0,0,9,6,8,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72067 : Forces 13 101 10 [1,3,0,0,9,6,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130670⟩, step130671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130672⟩, True.intro⟩, True.intro⟩, step130673⟩, True.intro⟩
  decide +kernel

theorem step72068 : Forces 13 101 10 [1,3,0,0,0,6,8,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step72069 : Forces 13 101 10 [1,3,0,0,0,6,8,0,7,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33498 : Forces 13 101 9 [1,3,0,0,0,6,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72065⟩, step72066⟩, step72067⟩, True.intro⟩, True.intro⟩, step72068⟩, True.intro⟩, True.intro⟩, step72069⟩, True.intro⟩
  decide +kernel

theorem step33499 : Forces 13 101 9 [1,3,0,0,0,6,0,8,7,5,0,2] [] Required := by
  refine priced 10001 [(417,p 0x64c5a862d231682a49cc44d34518828c2),(416,p 0x64c5a862d231682a49cc44d2c418820c2),(417,p 0x64c5a862d231682641cc3cd2c418820c2)] ?_
  decide +kernel

theorem step33500 : Forces 13 101 9 [1,3,0,0,0,6,0,0,7,5,8,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14729 : Forces 13 101 8 [1,3,0,0,0,6,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step33494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33495⟩, step33496⟩, step33497⟩, True.intro⟩, step33498⟩, step33499⟩, True.intro⟩, True.intro⟩, step33500⟩, True.intro⟩
  decide +kernel

theorem step33501 : Forces 13 101 9 [1,3,0,0,0,6,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33502 : Forces 13 101 9 [1,3,8,0,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step130674 : Forces 13 101 11 [1,3,0,8,0,6,0,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130675 : Forces 13 101 11 [1,3,10,8,0,6,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205592 : Forces 13 101 12 [1,3,0,8,10,6,0,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step205593 : Forces 13 101 12 [1,3,11,8,10,6,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373809 : Forces 13 101 14 [1,3,0,8,10,6,11,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373810 : Forces 13 101 14 [1,3,13,8,10,6,11,0,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step373811 : Forces 13 101 14 [1,3,0,8,10,6,11,13,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step373812 : Forces 13 101 14 [1,3,0,8,10,6,11,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296565 : Forces 13 101 13 [1,3,0,8,10,6,11,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373811⟩, step373812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205594 : Forces 13 101 12 [1,3,0,8,10,6,11,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296565
  decide +kernel

theorem step373813 : Forces 13 101 14 [1,3,0,8,10,6,0,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373814 : Forces 13 101 14 [1,3,13,8,10,6,0,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step373815 : Forces 13 101 14 [1,3,0,8,10,6,13,11,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step373816 : Forces 13 101 14 [1,3,0,8,10,6,0,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296566 : Forces 13 101 13 [1,3,0,8,10,6,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373815⟩, True.intro⟩, step373816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205595 : Forces 13 101 12 [1,3,0,8,10,6,0,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296566
  decide +kernel

theorem step205596 : Forces 13 101 12 [1,3,0,8,10,6,0,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step130676 : Forces 13 101 11 [1,3,0,8,10,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205594⟩, step205595⟩, step205596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205597 : Forces 13 101 12 [1,3,0,8,0,6,10,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205598 : Forces 13 101 12 [1,3,11,8,0,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373817 : Forces 13 101 14 [1,3,0,8,11,6,10,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373818 : Forces 13 101 14 [1,3,13,8,11,6,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step437382 : Forces 13 101 16 [1,3,0,8,11,6,10,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437383 : Forces 13 101 16 [1,3,15,8,11,6,10,13,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step437384 : Forces 13 101 16 [1,3,0,8,11,6,10,13,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step416455 : Forces 13 101 15 [1,3,0,8,11,6,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step437382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373819 : Forces 13 101 14 [1,3,0,8,11,6,10,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416455
  decide +kernel

theorem step373820 : Forces 13 101 14 [1,3,0,8,11,6,10,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296567 : Forces 13 101 13 [1,3,0,8,11,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373819⟩, step373820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205599 : Forces 13 101 12 [1,3,0,8,11,6,10,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296567
  decide +kernel

theorem step373821 : Forces 13 101 14 [1,3,0,8,0,6,10,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373822 : Forces 13 101 14 [1,3,13,8,0,6,10,11,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step373823 : Forces 13 101 14 [1,3,0,8,13,6,10,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373824 : Forces 13 101 14 [1,3,0,8,0,6,10,11,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296568 : Forces 13 101 13 [1,3,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373822⟩, True.intro⟩, step373823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205600 : Forces 13 101 12 [1,3,0,8,0,6,10,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296568
  decide +kernel

theorem step205601 : Forces 13 101 12 [1,3,0,8,0,6,10,0,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130677 : Forces 13 101 11 [1,3,0,8,0,6,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205598⟩, True.intro⟩, step205599⟩, True.intro⟩, True.intro⟩, step205600⟩, step205601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205602 : Forces 13 101 12 [1,3,0,8,0,6,0,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205603 : Forces 13 101 12 [1,3,11,8,0,6,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373825 : Forces 13 101 14 [1,3,0,8,11,6,0,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373826 : Forces 13 101 14 [1,3,13,8,11,6,0,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step373827 : Forces 13 101 14 [1,3,0,8,11,6,13,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373828 : Forces 13 101 14 [1,3,0,8,11,6,0,10,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step296569 : Forces 13 101 13 [1,3,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373827⟩, True.intro⟩, step373828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205604 : Forces 13 101 12 [1,3,0,8,11,6,0,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296569
  decide +kernel

theorem step373829 : Forces 13 101 14 [1,3,0,8,0,6,11,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373830 : Forces 13 101 14 [1,3,13,8,0,6,11,10,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step373831 : Forces 13 101 14 [1,3,0,8,13,6,11,10,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373832 : Forces 13 101 14 [1,3,0,8,0,6,11,10,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296570 : Forces 13 101 13 [1,3,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373830⟩, True.intro⟩, step373831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205605 : Forces 13 101 12 [1,3,0,8,0,6,11,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296570
  decide +kernel

theorem step205606 : Forces 13 101 12 [1,3,0,8,0,6,0,10,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step130678 : Forces 13 101 11 [1,3,0,8,0,6,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205603⟩, True.intro⟩, step205604⟩, True.intro⟩, step205605⟩, True.intro⟩, step205606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130679 : Forces 13 101 11 [1,3,0,8,0,6,0,0,10,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step72070 : Forces 13 101 10 [1,3,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130675⟩, True.intro⟩, step130676⟩, True.intro⟩, step130677⟩, step130678⟩, step130679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33503 : Forces 13 101 9 [1,3,0,8,0,6,0,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72070
  decide +kernel

theorem step33504 : Forces 13 101 9 [1,3,0,0,8,6,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step33505 : Forces 13 101 9 [1,3,0,0,0,6,8,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step130680 : Forces 13 101 11 [1,3,0,0,0,6,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step130681 : Forces 13 101 11 [1,3,10,0,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205607 : Forces 13 101 12 [1,3,0,10,0,6,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205608 : Forces 13 101 12 [1,3,11,10,0,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373833 : Forces 13 101 14 [1,3,0,10,11,6,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373834 : Forces 13 101 14 [1,3,13,10,11,6,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step373835 : Forces 13 101 14 [1,3,0,10,11,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373836 : Forces 13 101 14 [1,3,0,10,11,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296571 : Forces 13 101 13 [1,3,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373835⟩, True.intro⟩, step373836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205609 : Forces 13 101 12 [1,3,0,10,11,6,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296571
  decide +kernel

theorem step373837 : Forces 13 101 14 [1,3,0,10,0,6,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373838 : Forces 13 101 14 [1,3,13,10,0,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step373839 : Forces 13 101 14 [1,3,0,10,13,6,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373840 : Forces 13 101 14 [1,3,0,10,0,6,11,8,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step296572 : Forces 13 101 13 [1,3,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373838⟩, True.intro⟩, step373839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205610 : Forces 13 101 12 [1,3,0,10,0,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296572
  decide +kernel

theorem step205611 : Forces 13 101 12 [1,3,0,10,0,6,0,8,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step130682 : Forces 13 101 11 [1,3,0,10,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205608⟩, True.intro⟩, step205609⟩, True.intro⟩, step205610⟩, True.intro⟩, step205611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205612 : Forces 13 101 12 [1,3,0,0,10,6,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205613 : Forces 13 101 12 [1,3,11,0,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373841 : Forces 13 101 14 [1,3,0,11,10,6,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373842 : Forces 13 101 14 [1,3,13,11,10,6,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step373843 : Forces 13 101 14 [1,3,0,11,10,6,13,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step373844 : Forces 13 101 14 [1,3,0,11,10,6,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296573 : Forces 13 101 13 [1,3,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373843⟩, True.intro⟩, step373844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205614 : Forces 13 101 12 [1,3,0,11,10,6,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296573
  decide +kernel

theorem step373845 : Forces 13 101 14 [1,3,0,0,10,6,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373846 : Forces 13 101 14 [1,3,13,0,10,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step437385 : Forces 13 101 16 [1,3,0,13,10,6,11,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437386 : Forces 13 101 16 [1,3,15,13,10,6,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437387 : Forces 13 101 16 [1,3,0,13,10,6,11,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416456 : Forces 13 101 15 [1,3,0,13,10,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373847 : Forces 13 101 14 [1,3,0,13,10,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416456
  decide +kernel

theorem step373848 : Forces 13 101 14 [1,3,0,0,10,6,11,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296574 : Forces 13 101 13 [1,3,0,0,10,6,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373846⟩, step373847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205615 : Forces 13 101 12 [1,3,0,0,10,6,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296574
  decide +kernel

theorem step205616 : Forces 13 101 12 [1,3,0,0,10,6,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step130683 : Forces 13 101 11 [1,3,0,0,10,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205613⟩, step205614⟩, True.intro⟩, True.intro⟩, step205615⟩, True.intro⟩, step205616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205617 : Forces 13 101 12 [1,3,0,0,0,6,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step205618 : Forces 13 101 12 [1,3,11,0,0,6,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373849 : Forces 13 101 14 [1,3,0,11,0,6,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373850 : Forces 13 101 14 [1,3,13,11,0,6,10,8,0,5,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step373851 : Forces 13 101 14 [1,3,0,11,13,6,10,8,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step373852 : Forces 13 101 14 [1,3,0,11,0,6,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296575 : Forces 13 101 13 [1,3,0,11,0,6,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373850⟩, True.intro⟩, step373851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205619 : Forces 13 101 12 [1,3,0,11,0,6,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296575
  decide +kernel

theorem step373853 : Forces 13 101 14 [1,3,0,0,11,6,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373854 : Forces 13 101 14 [1,3,13,0,11,6,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step373855 : Forces 13 101 14 [1,3,0,13,11,6,10,8,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step373856 : Forces 13 101 14 [1,3,0,0,11,6,10,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296576 : Forces 13 101 13 [1,3,0,0,11,6,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373854⟩, step373855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205620 : Forces 13 101 12 [1,3,0,0,11,6,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296576
  decide +kernel

theorem step205621 : Forces 13 101 12 [1,3,0,0,0,6,10,8,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step130684 : Forces 13 101 11 [1,3,0,0,0,6,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205618⟩, step205619⟩, step205620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130685 : Forces 13 101 11 [1,3,0,0,0,6,0,8,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72071 : Forces 13 101 10 [1,3,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step130680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130681⟩, step130682⟩, step130683⟩, True.intro⟩, step130684⟩, True.intro⟩, step130685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33506 : Forces 13 101 9 [1,3,0,0,0,6,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72071
  decide +kernel

theorem step33507 : Forces 13 101 9 [1,3,0,0,0,6,0,0,8,5,7,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14730 : Forces 13 101 8 [1,3,0,0,0,6,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step33501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33502⟩, step33503⟩, step33504⟩, True.intro⟩, step33505⟩, step33506⟩, step33507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14731 : Forces 13 101 8 [1,3,0,0,0,0,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
