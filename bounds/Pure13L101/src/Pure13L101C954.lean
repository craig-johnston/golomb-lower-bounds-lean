import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33321 : Forces 13 101 9 [1,3,0,0,0,7,0,0,5,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33322 : Forces 13 101 9 [1,3,8,0,0,7,0,0,5,6,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step71571 : Forces 13 101 10 [1,3,0,8,0,7,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71572 : Forces 13 101 10 [1,3,9,8,0,7,0,0,5,6,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step129748 : Forces 13 101 11 [1,3,0,8,9,7,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129749 : Forces 13 101 11 [1,3,10,8,9,7,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step129750 : Forces 13 101 11 [1,3,0,8,9,7,10,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129751 : Forces 13 101 11 [1,3,0,8,9,7,0,10,5,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step129752 : Forces 13 101 11 [1,3,0,8,9,7,0,0,5,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71573 : Forces 13 101 10 [1,3,0,8,9,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129750⟩, step129751⟩, True.intro⟩, True.intro⟩, step129752⟩, True.intro⟩
  decide +kernel

theorem step71574 : Forces 13 101 10 [1,3,0,8,0,7,9,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71575 : Forces 13 101 10 [1,3,0,8,0,7,0,9,5,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step71576 : Forces 13 101 10 [1,3,0,8,0,7,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33323 : Forces 13 101 9 [1,3,0,8,0,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71572⟩, True.intro⟩, step71573⟩, True.intro⟩, step71574⟩, step71575⟩, True.intro⟩, True.intro⟩, step71576⟩, True.intro⟩
  decide +kernel

theorem step71577 : Forces 13 101 10 [1,3,0,0,8,7,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step129753 : Forces 13 101 11 [1,3,9,0,8,7,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839478a41852082902),(1,p 0x3262d4316926990730739468841842082102),(1,p 0xc98b5134473982908)] ?_
  decide +kernel

theorem step129754 : Forces 13 101 11 [1,3,9,10,8,7,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step129755 : Forces 13 101 11 [1,3,9,0,8,7,10,0,5,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step129756 : Forces 13 101 11 [1,3,9,0,8,7,0,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129757 : Forces 13 101 11 [1,3,9,0,8,7,0,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71578 : Forces 13 101 10 [1,3,9,0,8,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129754⟩, True.intro⟩, True.intro⟩, step129755⟩, step129756⟩, True.intro⟩, True.intro⟩, step129757⟩, True.intro⟩
  decide +kernel

theorem step129758 : Forces 13 101 11 [1,3,0,9,8,7,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129759 : Forces 13 101 11 [1,3,10,9,8,7,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step129760 : Forces 13 101 11 [1,3,0,9,8,7,10,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129761 : Forces 13 101 11 [1,3,0,9,8,7,0,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129762 : Forces 13 101 11 [1,3,0,9,8,7,0,0,5,6,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa239cc24318818c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step71579 : Forces 13 101 10 [1,3,0,9,8,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129760⟩, step129761⟩, True.intro⟩, True.intro⟩, step129762⟩, True.intro⟩
  decide +kernel

theorem step129763 : Forces 13 101 11 [1,3,0,0,8,7,9,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295608 : Forces 13 101 13 [1,3,10,0,8,7,9,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295609 : Forces 13 101 13 [1,3,10,12,8,7,9,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step295610 : Forces 13 101 13 [1,3,10,0,8,7,9,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step295611 : Forces 13 101 13 [1,3,10,0,8,7,9,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204602 : Forces 13 101 12 [1,3,10,0,8,7,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295610⟩, True.intro⟩, True.intro⟩, step295611⟩, True.intro⟩
  decide +kernel

theorem step129764 : Forces 13 101 11 [1,3,10,0,8,7,9,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204602
  decide +kernel

theorem step295612 : Forces 13 101 13 [1,3,0,10,8,7,9,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295613 : Forces 13 101 13 [1,3,12,10,8,7,9,0,5,6,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295614 : Forces 13 101 13 [1,3,0,10,8,7,9,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step295615 : Forces 13 101 13 [1,3,0,10,8,7,9,0,5,6,12,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204603 : Forces 13 101 12 [1,3,0,10,8,7,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295614⟩, True.intro⟩, True.intro⟩, step295615⟩, True.intro⟩
  decide +kernel

theorem step129765 : Forces 13 101 11 [1,3,0,10,8,7,9,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204603
  decide +kernel

theorem step129766 : Forces 13 101 11 [1,3,0,0,8,7,9,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129767 : Forces 13 101 11 [1,3,0,0,8,7,9,0,5,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step71580 : Forces 13 101 10 [1,3,0,0,8,7,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129764⟩, step129765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129766⟩, True.intro⟩, True.intro⟩, step129767⟩, True.intro⟩
  decide +kernel

theorem step71581 : Forces 13 101 10 [1,3,0,0,8,7,0,9,5,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step71582 : Forces 13 101 10 [1,3,0,0,8,7,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33324 : Forces 13 101 9 [1,3,0,0,8,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71578⟩, step71579⟩, True.intro⟩, True.intro⟩, step71580⟩, step71581⟩, True.intro⟩, True.intro⟩, step71582⟩, True.intro⟩
  decide +kernel

theorem step71583 : Forces 13 101 10 [1,3,0,0,0,7,8,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step129768 : Forces 13 101 11 [1,3,9,0,0,7,8,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step129769 : Forces 13 101 11 [1,3,9,10,0,7,8,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step416166 : Forces 13 101 15 [1,3,9,0,10,7,8,0,5,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416167 : Forces 13 101 15 [1,3,9,14,10,7,8,0,5,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416168 : Forces 13 101 15 [1,3,9,0,10,7,8,14,5,6,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416169 : Forces 13 101 15 [1,3,9,0,10,7,8,0,5,6,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step373129 : Forces 13 101 14 [1,3,9,0,10,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step416166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416168⟩, True.intro⟩, True.intro⟩, step416169⟩, True.intro⟩
  decide +kernel

theorem step295616 : Forces 13 101 13 [1,3,9,0,10,7,8,0,5,6,0,2] [] Required := by
  refine advance 0 3 ?_ step373129
  decide +kernel

theorem step204604 : Forces 13 101 12 [1,3,9,0,10,7,8,0,5,6,0,2] [] Required := by
  refine advance 1 3 ?_ step295616
  decide +kernel

theorem step129770 : Forces 13 101 11 [1,3,9,0,10,7,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204604
  decide +kernel

theorem step129771 : Forces 13 101 11 [1,3,9,0,0,7,8,10,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129772 : Forces 13 101 11 [1,3,9,0,0,7,8,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71584 : Forces 13 101 10 [1,3,9,0,0,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129769⟩, step129770⟩, True.intro⟩, True.intro⟩, step129771⟩, True.intro⟩, True.intro⟩, step129772⟩, True.intro⟩
  decide +kernel

theorem step71585 : Forces 13 101 10 [1,3,0,9,0,7,8,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129773 : Forces 13 101 11 [1,3,0,0,9,7,8,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295617 : Forces 13 101 13 [1,3,10,0,9,7,8,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295618 : Forces 13 101 13 [1,3,10,12,9,7,8,0,5,6,0,2] [] Required := by
  refine priced 9998 [(714,p 0xc98b50c5a4a948389418420a),(357,p 0x316b26420e),(2500,p 0xc5ac4210)] ?_
  decide +kernel

theorem step295619 : Forces 13 101 13 [1,3,10,0,9,7,8,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step295620 : Forces 13 101 13 [1,3,10,0,9,7,8,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204605 : Forces 13 101 12 [1,3,10,0,9,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295619⟩, True.intro⟩, True.intro⟩, step295620⟩, True.intro⟩
  decide +kernel

theorem step129774 : Forces 13 101 11 [1,3,10,0,9,7,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204605
  decide +kernel

theorem step295621 : Forces 13 101 13 [1,3,0,10,9,7,8,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295622 : Forces 13 101 13 [1,3,12,10,9,7,8,0,5,6,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step295623 : Forces 13 101 13 [1,3,0,10,9,7,8,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step373130 : Forces 13 101 14 [1,3,0,10,9,7,8,0,5,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373131 : Forces 13 101 14 [1,3,13,10,9,7,8,0,5,6,12,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step373132 : Forces 13 101 14 [1,3,0,10,9,7,8,13,5,6,12,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step295624 : Forces 13 101 13 [1,3,0,10,9,7,8,0,5,6,12,2] [] Required := by
  refine splitGap ?_ step373130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204606 : Forces 13 101 12 [1,3,0,10,9,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295623⟩, True.intro⟩, True.intro⟩, step295624⟩, True.intro⟩
  decide +kernel

theorem step129775 : Forces 13 101 11 [1,3,0,10,9,7,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204606
  decide +kernel

theorem step129776 : Forces 13 101 11 [1,3,0,0,9,7,8,10,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129777 : Forces 13 101 11 [1,3,0,0,9,7,8,0,5,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71586 : Forces 13 101 10 [1,3,0,0,9,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129774⟩, step129775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129776⟩, True.intro⟩, True.intro⟩, step129777⟩, True.intro⟩
  decide +kernel

theorem step71587 : Forces 13 101 10 [1,3,0,0,0,7,8,9,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step71588 : Forces 13 101 10 [1,3,0,0,0,7,8,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33325 : Forces 13 101 9 [1,3,0,0,0,7,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71584⟩, step71585⟩, step71586⟩, True.intro⟩, True.intro⟩, step71587⟩, True.intro⟩, True.intro⟩, step71588⟩, True.intro⟩
  decide +kernel

theorem step33326 : Forces 13 101 9 [1,3,0,0,0,7,0,8,5,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step33327 : Forces 13 101 9 [1,3,0,0,0,7,0,0,5,6,8,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14687 : Forces 13 101 8 [1,3,0,0,0,7,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step33321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33322⟩, step33323⟩, step33324⟩, True.intro⟩, step33325⟩, step33326⟩, True.intro⟩, True.intro⟩, step33327⟩, True.intro⟩
  decide +kernel

theorem step33328 : Forces 13 101 9 [1,3,0,0,0,0,7,0,5,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33329 : Forces 13 101 9 [1,3,8,0,0,0,7,0,5,6,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step71589 : Forces 13 101 10 [1,3,0,8,0,0,7,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71590 : Forces 13 101 10 [1,3,9,8,0,0,7,0,5,6,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step129778 : Forces 13 101 11 [1,3,0,8,9,0,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129779 : Forces 13 101 11 [1,3,10,8,9,0,7,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step129780 : Forces 13 101 11 [1,3,0,8,9,10,7,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129781 : Forces 13 101 11 [1,3,0,8,9,0,7,10,5,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step129782 : Forces 13 101 11 [1,3,0,8,9,0,7,0,5,6,10,2] [] Required := by
  refine priced 10000 [(667,p 0x32520e4c731439882c518828c2),(666,p 0x2a4a0e3c7314318824418820c2),(1334,p 0x318c)] ?_
  decide +kernel

theorem step71591 : Forces 13 101 10 [1,3,0,8,9,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129779⟩, True.intro⟩, True.intro⟩, step129780⟩, True.intro⟩, step129781⟩, True.intro⟩, True.intro⟩, step129782⟩, True.intro⟩
  decide +kernel

theorem step71592 : Forces 13 101 10 [1,3,0,8,0,9,7,0,5,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x19316a18b49525071e314824418820c2)] ?_
  decide +kernel

theorem step71593 : Forces 13 101 10 [1,3,0,8,0,0,7,9,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step71594 : Forces 13 101 10 [1,3,0,8,0,0,7,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33330 : Forces 13 101 9 [1,3,0,8,0,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71590⟩, True.intro⟩, step71591⟩, step71592⟩, True.intro⟩, step71593⟩, True.intro⟩, True.intro⟩, step71594⟩, True.intro⟩
  decide +kernel

theorem step71595 : Forces 13 101 10 [1,3,0,0,8,0,7,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129783 : Forces 13 101 11 [1,3,9,0,8,0,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step129784 : Forces 13 101 11 [1,3,9,10,8,0,7,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step416170 : Forces 13 101 15 [1,3,9,0,8,10,7,0,5,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416171 : Forces 13 101 15 [1,3,9,14,8,10,7,0,5,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416172 : Forces 13 101 15 [1,3,9,0,8,10,7,14,5,6,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416173 : Forces 13 101 15 [1,3,9,0,8,10,7,0,5,6,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step373133 : Forces 13 101 14 [1,3,9,0,8,10,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step416170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416172⟩, True.intro⟩, True.intro⟩, step416173⟩, True.intro⟩
  decide +kernel

theorem step295625 : Forces 13 101 13 [1,3,9,0,8,10,7,0,5,6,0,2] [] Required := by
  refine advance 0 3 ?_ step373133
  decide +kernel

theorem step204607 : Forces 13 101 12 [1,3,9,0,8,10,7,0,5,6,0,2] [] Required := by
  refine advance 1 3 ?_ step295625
  decide +kernel

theorem step129785 : Forces 13 101 11 [1,3,9,0,8,10,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204607
  decide +kernel

theorem step129786 : Forces 13 101 11 [1,3,9,0,8,0,7,10,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step129787 : Forces 13 101 11 [1,3,9,0,8,0,7,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71596 : Forces 13 101 10 [1,3,9,0,8,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129784⟩, True.intro⟩, step129785⟩, True.intro⟩, step129786⟩, True.intro⟩, True.intro⟩, step129787⟩, True.intro⟩
  decide +kernel

theorem step129788 : Forces 13 101 11 [1,3,0,9,8,0,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129789 : Forces 13 101 11 [1,3,10,9,8,0,7,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step129790 : Forces 13 101 11 [1,3,0,9,8,10,7,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129791 : Forces 13 101 11 [1,3,0,9,8,0,7,10,5,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step373134 : Forces 13 101 14 [1,3,0,9,8,0,7,0,5,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373135 : Forces 13 101 14 [1,3,13,9,8,0,7,0,5,6,10,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step373136 : Forces 13 101 14 [1,3,0,9,8,13,7,0,5,6,10,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step373137 : Forces 13 101 14 [1,3,0,9,8,0,7,13,5,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step295626 : Forces 13 101 13 [1,3,0,9,8,0,7,0,5,6,10,2] [] Required := by
  refine splitGap ?_ step373134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373135⟩, True.intro⟩, True.intro⟩, step373136⟩, True.intro⟩, step373137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204608 : Forces 13 101 12 [1,3,0,9,8,0,7,0,5,6,10,2] [] Required := by
  refine advance 10 12 ?_ step295626
  decide +kernel

theorem step129792 : Forces 13 101 11 [1,3,0,9,8,0,7,0,5,6,10,2] [] Required := by
  refine advance 8 10 ?_ step204608
  decide +kernel

theorem step71597 : Forces 13 101 10 [1,3,0,9,8,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129789⟩, True.intro⟩, True.intro⟩, step129790⟩, True.intro⟩, step129791⟩, True.intro⟩, True.intro⟩, step129792⟩, True.intro⟩
  decide +kernel

theorem step129793 : Forces 13 101 11 [1,3,0,0,8,9,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295627 : Forces 13 101 13 [1,3,10,0,8,9,7,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295628 : Forces 13 101 13 [1,3,10,12,8,9,7,0,5,6,0,2] [] Required := by
  refine priced 10001 [(286,p 0xc98b50c5a4b94838a418420a),(571,p 0x64c5a862d254941c420c),(1143,p 0x19316a26420e)] ?_
  decide +kernel

theorem step295629 : Forces 13 101 13 [1,3,10,0,8,9,7,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295630 : Forces 13 101 13 [1,3,10,0,8,9,7,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204609 : Forces 13 101 12 [1,3,10,0,8,9,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295629⟩, True.intro⟩, True.intro⟩, step295630⟩, True.intro⟩
  decide +kernel

theorem step129794 : Forces 13 101 11 [1,3,10,0,8,9,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204609
  decide +kernel

theorem step295631 : Forces 13 101 13 [1,3,0,10,8,9,7,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295632 : Forces 13 101 13 [1,3,12,10,8,9,7,0,5,6,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295633 : Forces 13 101 13 [1,3,0,10,8,9,7,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295634 : Forces 13 101 13 [1,3,0,10,8,9,7,0,5,6,12,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204610 : Forces 13 101 12 [1,3,0,10,8,9,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295633⟩, True.intro⟩, True.intro⟩, step295634⟩, True.intro⟩
  decide +kernel

theorem step129795 : Forces 13 101 11 [1,3,0,10,8,9,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204610
  decide +kernel

theorem step129796 : Forces 13 101 11 [1,3,0,0,8,9,7,10,5,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step129797 : Forces 13 101 11 [1,3,0,0,8,9,7,0,5,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step71598 : Forces 13 101 10 [1,3,0,0,8,9,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129794⟩, step129795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129796⟩, True.intro⟩, True.intro⟩, step129797⟩, True.intro⟩
  decide +kernel

theorem step71599 : Forces 13 101 10 [1,3,0,0,8,0,7,9,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step71600 : Forces 13 101 10 [1,3,0,0,8,0,7,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33331 : Forces 13 101 9 [1,3,0,0,8,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71596⟩, step71597⟩, True.intro⟩, step71598⟩, True.intro⟩, step71599⟩, True.intro⟩, True.intro⟩, step71600⟩, True.intro⟩
  decide +kernel

theorem step71601 : Forces 13 101 10 [1,3,0,0,0,8,7,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step129798 : Forces 13 101 11 [1,3,9,0,0,8,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step129799 : Forces 13 101 11 [1,3,9,10,0,8,7,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step416174 : Forces 13 101 15 [1,3,9,0,10,8,7,0,5,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416175 : Forces 13 101 15 [1,3,9,14,10,8,7,0,5,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416176 : Forces 13 101 15 [1,3,9,0,10,8,7,14,5,6,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416177 : Forces 13 101 15 [1,3,9,0,10,8,7,0,5,6,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step373138 : Forces 13 101 14 [1,3,9,0,10,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step416174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416176⟩, True.intro⟩, True.intro⟩, step416177⟩, True.intro⟩
  decide +kernel

theorem step295635 : Forces 13 101 13 [1,3,9,0,10,8,7,0,5,6,0,2] [] Required := by
  refine advance 0 3 ?_ step373138
  decide +kernel

theorem step204611 : Forces 13 101 12 [1,3,9,0,10,8,7,0,5,6,0,2] [] Required := by
  refine advance 1 3 ?_ step295635
  decide +kernel

theorem step129800 : Forces 13 101 11 [1,3,9,0,10,8,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204611
  decide +kernel

theorem step129801 : Forces 13 101 11 [1,3,9,0,0,8,7,10,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129802 : Forces 13 101 11 [1,3,9,0,0,8,7,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71602 : Forces 13 101 10 [1,3,9,0,0,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129799⟩, step129800⟩, True.intro⟩, True.intro⟩, step129801⟩, True.intro⟩, True.intro⟩, step129802⟩, True.intro⟩
  decide +kernel

theorem step71603 : Forces 13 101 10 [1,3,0,9,0,8,7,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129803 : Forces 13 101 11 [1,3,0,0,9,8,7,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295636 : Forces 13 101 13 [1,3,10,0,9,8,7,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295637 : Forces 13 101 13 [1,3,10,12,9,8,7,0,5,6,0,2] [] Required := by
  refine priced 10001 [(286,p 0xc98b50c5a4b94838a418420a),(571,p 0x64c5a862d254941c420c),(1143,p 0x19316a26420e)] ?_
  decide +kernel

theorem step295638 : Forces 13 101 13 [1,3,10,0,9,8,7,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295639 : Forces 13 101 13 [1,3,10,0,9,8,7,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204612 : Forces 13 101 12 [1,3,10,0,9,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295638⟩, True.intro⟩, True.intro⟩, step295639⟩, True.intro⟩
  decide +kernel

theorem step129804 : Forces 13 101 11 [1,3,10,0,9,8,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204612
  decide +kernel

theorem step295640 : Forces 13 101 13 [1,3,0,10,9,8,7,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295641 : Forces 13 101 13 [1,3,12,10,9,8,7,0,5,6,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step295642 : Forces 13 101 13 [1,3,0,10,9,8,7,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step373139 : Forces 13 101 14 [1,3,0,10,9,8,7,0,5,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373140 : Forces 13 101 14 [1,3,13,10,9,8,7,0,5,6,12,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step373141 : Forces 13 101 14 [1,3,0,10,9,8,7,13,5,6,12,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step295643 : Forces 13 101 13 [1,3,0,10,9,8,7,0,5,6,12,2] [] Required := by
  refine splitGap ?_ step373139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204613 : Forces 13 101 12 [1,3,0,10,9,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295642⟩, True.intro⟩, True.intro⟩, step295643⟩, True.intro⟩
  decide +kernel

theorem step129805 : Forces 13 101 11 [1,3,0,10,9,8,7,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204613
  decide +kernel

theorem step129806 : Forces 13 101 11 [1,3,0,0,9,8,7,10,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129807 : Forces 13 101 11 [1,3,0,0,9,8,7,0,5,6,10,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step71604 : Forces 13 101 10 [1,3,0,0,9,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129804⟩, step129805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129806⟩, True.intro⟩, True.intro⟩, step129807⟩, True.intro⟩
  decide +kernel

theorem step71605 : Forces 13 101 10 [1,3,0,0,0,8,7,9,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step71606 : Forces 13 101 10 [1,3,0,0,0,8,7,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33332 : Forces 13 101 9 [1,3,0,0,0,8,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71602⟩, step71603⟩, step71604⟩, True.intro⟩, True.intro⟩, step71605⟩, True.intro⟩, True.intro⟩, step71606⟩, True.intro⟩
  decide +kernel

theorem step33333 : Forces 13 101 9 [1,3,0,0,0,0,7,8,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step33334 : Forces 13 101 9 [1,3,0,0,0,0,7,0,5,6,8,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cb24418818c2),(1,p 0x6962108)] ?_
  decide +kernel

theorem step14688 : Forces 13 101 8 [1,3,0,0,0,0,7,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step33328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33329⟩, step33330⟩, step33331⟩, step33332⟩, True.intro⟩, step33333⟩, True.intro⟩, True.intro⟩, step33334⟩, True.intro⟩
  decide +kernel

theorem step14689 : Forces 13 101 8 [1,3,0,0,0,0,0,7,5,6,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

theorem step14690 : Forces 13 101 8 [1,3,0,0,0,0,0,0,5,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step14691 : Forces 13 101 8 [1,3,0,0,0,0,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step14692 : Forces 13 101 8 [1,3,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a279a58841842082102),(1666,p 0x89e6962108),(3334,p 0x2279a294a)] ?_
  decide +kernel

end Pure13L101
