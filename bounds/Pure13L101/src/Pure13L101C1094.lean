import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7189 : Forces 13 101 7 [1,0,0,3,0,0,4,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step35033 : Forces 13 101 9 [1,6,0,3,0,0,4,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step35034 : Forces 13 101 9 [1,6,8,3,0,0,4,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step35035 : Forces 13 101 9 [1,6,0,3,8,0,4,0,0,5,0,2] [] Required := by
  refine priced 25 [(1,p 0x64c5a8cae520e4c831441882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step74738 : Forces 13 101 10 [1,6,0,3,0,8,4,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74739 : Forces 13 101 10 [1,6,9,3,0,8,4,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74740 : Forces 13 101 10 [1,6,0,3,9,8,4,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step134601 : Forces 13 101 11 [1,6,0,3,0,8,4,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134602 : Forces 13 101 11 [1,6,10,3,0,8,4,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134603 : Forces 13 101 11 [1,6,0,3,10,8,4,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134604 : Forces 13 101 11 [1,6,0,3,0,8,4,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134605 : Forces 13 101 11 [1,6,0,3,0,8,4,9,0,5,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step74741 : Forces 13 101 10 [1,6,0,3,0,8,4,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step134601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134602⟩, True.intro⟩, step134603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134604⟩, True.intro⟩, step134605⟩, True.intro⟩
  decide +kernel

theorem step74742 : Forces 13 101 10 [1,6,0,3,0,8,4,0,9,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134606 : Forces 13 101 11 [1,6,0,3,0,8,4,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134607 : Forces 13 101 11 [1,6,10,3,0,8,4,0,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134608 : Forces 13 101 11 [1,6,0,3,10,8,4,0,0,5,9,2] [] Required := by
  refine priced 16 [(1,p 0x655250710830841442082c518828c2),(1,p 0x194c941c420c2c418820c2),(3,p 0x264210)] ?_
  decide +kernel

theorem step134609 : Forces 13 101 11 [1,6,0,3,0,8,4,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step134610 : Forces 13 101 11 [1,6,0,3,0,8,4,0,10,5,9,2] [] Required := by
  refine priced 10002 [(556,p 0x2a520e21061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2),(555,p 0x2108162948)] ?_
  decide +kernel

theorem step74743 : Forces 13 101 10 [1,6,0,3,0,8,4,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step134606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134607⟩, True.intro⟩, step134608⟩, True.intro⟩, True.intro⟩, step134609⟩, step134610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35036 : Forces 13 101 9 [1,6,0,3,0,8,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step74738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74739⟩, True.intro⟩, step74740⟩, True.intro⟩, True.intro⟩, step74741⟩, step74742⟩, True.intro⟩, step74743⟩, True.intro⟩
  decide +kernel

theorem step74744 : Forces 13 101 10 [1,6,0,3,0,0,4,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74745 : Forces 13 101 10 [1,6,9,3,0,0,4,8,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74746 : Forces 13 101 10 [1,6,0,3,9,0,4,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step134611 : Forces 13 101 11 [1,6,0,3,0,9,4,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134612 : Forces 13 101 11 [1,6,10,3,0,9,4,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step134613 : Forces 13 101 11 [1,6,0,3,10,9,4,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134614 : Forces 13 101 11 [1,6,0,3,0,9,4,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134615 : Forces 13 101 11 [1,6,0,3,0,9,4,8,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step74747 : Forces 13 101 10 [1,6,0,3,0,9,4,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step134611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134612⟩, True.intro⟩, step134613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134614⟩, True.intro⟩, step134615⟩, True.intro⟩
  decide +kernel

theorem step74748 : Forces 13 101 10 [1,6,0,3,0,0,4,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step134616 : Forces 13 101 11 [1,6,0,3,0,0,4,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134617 : Forces 13 101 11 [1,6,10,3,0,0,4,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134618 : Forces 13 101 11 [1,6,0,3,10,0,4,8,0,5,9,2] [] Required := by
  refine priced 10000 [(185,p 0x64c4a0624e4c831441882c518828c2),(93,p 0x64c4a0524e44831441882c518828c2),(741,p 0x64a4a0524e44831441882c518828c2),(92,p 0x64a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step134619 : Forces 13 101 11 [1,6,0,3,0,10,4,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step134620 : Forces 13 101 11 [1,6,0,3,0,0,4,8,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step74749 : Forces 13 101 10 [1,6,0,3,0,0,4,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step134616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134617⟩, True.intro⟩, step134618⟩, step134619⟩, True.intro⟩, True.intro⟩, step134620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35037 : Forces 13 101 9 [1,6,0,3,0,0,4,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step74744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74745⟩, True.intro⟩, step74746⟩, step74747⟩, True.intro⟩, True.intro⟩, step74748⟩, True.intro⟩, step74749⟩, True.intro⟩
  decide +kernel

theorem step35038 : Forces 13 101 9 [1,6,0,3,0,0,4,0,8,5,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74750 : Forces 13 101 10 [1,6,0,3,0,0,4,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74751 : Forces 13 101 10 [1,6,9,3,0,0,4,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210930 : Forces 13 101 12 [1,6,0,3,9,0,4,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210931 : Forces 13 101 12 [1,6,11,3,9,0,4,0,0,5,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step210932 : Forces 13 101 12 [1,6,0,3,9,11,4,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step210933 : Forces 13 101 12 [1,6,0,3,9,0,4,11,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step210934 : Forces 13 101 12 [1,6,0,3,9,0,4,0,11,5,8,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step134621 : Forces 13 101 11 [1,6,0,3,9,0,4,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step210930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210931⟩, True.intro⟩, True.intro⟩, step210932⟩, True.intro⟩, step210933⟩, step210934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74752 : Forces 13 101 10 [1,6,0,3,9,0,4,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step134621
  decide +kernel

theorem step74753 : Forces 13 101 10 [1,6,0,3,0,9,4,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step74754 : Forces 13 101 10 [1,6,0,3,0,0,4,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step74755 : Forces 13 101 10 [1,6,0,3,0,0,4,0,9,5,8,2] [] Required := by
  refine priced 10003 [(476,p 0x54a41c89e39482c518828c2),(953,p 0x54a41c89e394824418820c2)] ?_
  decide +kernel

theorem step35039 : Forces 13 101 9 [1,6,0,3,0,0,4,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step74750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74751⟩, True.intro⟩, step74752⟩, step74753⟩, True.intro⟩, step74754⟩, step74755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15624 : Forces 13 101 8 [1,6,0,3,0,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step35033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35034⟩, True.intro⟩, step35035⟩, step35036⟩, True.intro⟩, step35037⟩, step35038⟩, True.intro⟩, step35039⟩, True.intro⟩
  decide +kernel

theorem step7190 : Forces 13 101 7 [1,6,0,3,0,0,4,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step15624
  decide +kernel

theorem step7191 : Forces 13 101 7 [1,0,6,3,0,0,4,0,0,5,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step7192 : Forces 13 101 7 [1,0,0,3,6,0,4,0,0,5,0,2] [] Required := by
  refine priced 10002 [(368,p 0xc98b51964c41c89062883106962882),(147,p 0xc98b51954a41c89062873106962882),(367,p 0xc98b51954a41c89062873105962882),(147,p 0xc98b51954941c88e62873105962882),(221,p 0x19316a2a42103c631438a1082),(368,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step15625 : Forces 13 101 8 [1,0,0,3,0,6,4,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step74756 : Forces 13 101 10 [1,7,0,3,0,6,4,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74757 : Forces 13 101 10 [1,7,9,3,0,6,4,0,0,5,0,2] [] Required := by
  refine priced 10002 [(62,p 0x3262d4655290712831120a40e51872883942),(247,p 0x3262d4655290712830f1ca40c51852882942),(740,p 0x64c5a8ca64a0e21061e3148),(926,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step74758 : Forces 13 101 10 [1,7,0,3,9,6,4,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46552907128308414420834518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step74759 : Forces 13 101 10 [1,7,0,3,0,6,4,9,0,5,0,2] [] Required := by
  refine priced 10000 [(526,p 0x3262d464a4a0524e25262239482c418820c2),(527,p 0x19316a2a525025271e394824418820c2),(526,p 0x19316a2a525025271e314824418820c2),(1316,p 0x62d6)] ?_
  decide +kernel

theorem step74760 : Forces 13 101 10 [1,7,0,3,0,6,4,0,9,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74761 : Forces 13 101 10 [1,7,0,3,0,6,4,0,0,5,9,2] [] Required := by
  refine priced 10002 [(1250,p 0xcaa4a0e21061e394824418820c2),(417,p 0xaa6420e21061e394824418820c2),(833,p 0x4210)] ?_
  decide +kernel

theorem step35040 : Forces 13 101 9 [1,7,0,3,0,6,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step74756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74757⟩, True.intro⟩, step74758⟩, True.intro⟩, True.intro⟩, step74759⟩, step74760⟩, True.intro⟩, step74761⟩, True.intro⟩
  decide +kernel

theorem step15626 : Forces 13 101 8 [1,7,0,3,0,6,4,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35040
  decide +kernel

theorem step15627 : Forces 13 101 8 [1,0,7,3,0,6,4,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 10 ?_
  decide +kernel

theorem step15628 : Forces 13 101 8 [1,0,0,3,7,6,4,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 10 ?_
  decide +kernel

theorem step15629 : Forces 13 101 8 [1,0,0,3,0,6,4,7,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15630 : Forces 13 101 8 [1,0,0,3,0,6,4,0,7,5,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step15631 : Forces 13 101 8 [1,0,0,3,0,6,4,0,0,5,7,2] [] Required := by
  refine priced 10001 [(106,p 0x1964c41c520c4482907962882),(1171,p 0x1954941c420c3c72905922082),(106,p 0x9a2420e2c529048a1082),(213,p 0x26890838529448a1082),(744,p 0x21080a1082)] ?_
  decide +kernel

theorem step7193 : Forces 13 101 7 [1,0,0,3,0,6,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15626⟩, step15627⟩, True.intro⟩, step15628⟩, True.intro⟩, True.intro⟩, step15629⟩, step15630⟩, True.intro⟩, step15631⟩, True.intro⟩
  decide +kernel

theorem step15632 : Forces 13 101 8 [1,0,0,3,0,0,4,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step74762 : Forces 13 101 10 [1,7,0,3,0,0,4,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74763 : Forces 13 101 10 [1,7,9,3,0,0,4,6,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step74764 : Forces 13 101 10 [1,7,0,3,9,0,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step74765 : Forces 13 101 10 [1,7,0,3,0,9,4,6,0,5,0,2] [] Required := by
  refine priced 10003 [(391,p 0x3262d464c4a0624e29262241483c518828c2),(78,p 0x19316a2a525025272239482c418820c2),(781,p 0x19316a2a525025271e314824418820c2),(78,p 0xc98b51525281e314824418820c2),(2344,p 0x5ad6)] ?_
  decide +kernel

theorem step74766 : Forces 13 101 10 [1,7,0,3,0,0,4,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step303501 : Forces 13 101 13 [1,7,0,3,0,0,4,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303502 : Forces 13 101 13 [1,7,12,3,0,0,4,6,0,5,9,2] [] Required := by
  refine priced 10002 [(1429,p 0xa94940949c8962948),(2857,p 0x94a47962948)] ?_
  decide +kernel

theorem step303503 : Forces 13 101 13 [1,7,0,3,12,0,4,6,0,5,9,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831441882c518828c2),(1,p 0x731820c6)] ?_
  decide +kernel

theorem step303504 : Forces 13 101 13 [1,7,0,3,0,12,4,6,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step303505 : Forces 13 101 13 [1,7,0,3,0,0,4,6,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step210935 : Forces 13 101 12 [1,7,0,3,0,0,4,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step303501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303502⟩, True.intro⟩, step303503⟩, step303504⟩, True.intro⟩, True.intro⟩, step303505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134622 : Forces 13 101 11 [1,7,0,3,0,0,4,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step210935
  decide +kernel

theorem step74767 : Forces 13 101 10 [1,7,0,3,0,0,4,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step134622
  decide +kernel

theorem step35041 : Forces 13 101 9 [1,7,0,3,0,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step74762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74763⟩, True.intro⟩, step74764⟩, step74765⟩, True.intro⟩, True.intro⟩, step74766⟩, True.intro⟩, step74767⟩, True.intro⟩
  decide +kernel

theorem step15633 : Forces 13 101 8 [1,7,0,3,0,0,4,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35041
  decide +kernel

theorem step15634 : Forces 13 101 8 [1,0,7,3,0,0,4,6,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step15635 : Forces 13 101 8 [1,0,0,3,7,0,4,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step15636 : Forces 13 101 8 [1,0,0,3,0,7,4,6,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15637 : Forces 13 101 8 [1,0,0,3,0,0,4,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step15638 : Forces 13 101 8 [1,0,0,3,0,0,4,6,0,5,7,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x34529448a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step7194 : Forces 13 101 7 [1,0,0,3,0,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step15632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15633⟩, step15634⟩, True.intro⟩, step15635⟩, step15636⟩, True.intro⟩, True.intro⟩, step15637⟩, True.intro⟩, step15638⟩, True.intro⟩
  decide +kernel

theorem step7195 : Forces 13 101 7 [1,0,0,3,0,0,4,0,6,5,0,2] [] Required := by
  refine priced 9999 [(497,p 0xc98b50c5a4c9883933c72905962882),(124,p 0xc98b50c5a4a9283913c72905922082),(559,p 0xc98b50c5a4a92838f3c72905922082),(124,p 0xc98b50c5a4992838f3c62904922082),(62,p 0x325ad43cb14a40a1082)] ?_
  decide +kernel

theorem step15639 : Forces 13 101 8 [1,0,0,3,0,0,4,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step15640 : Forces 13 101 8 [1,7,0,3,0,0,4,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15641 : Forces 13 101 8 [1,0,7,3,0,0,4,0,0,5,6,2] [] Required := by
  refine priced 10001 [(116,p 0x1964c41c9a241481ca3162882),(78,p 0x1954941c8a241481ca3162882),(1085,p 0x1954941c89e314814a3122082),(349,p 0x9a2420e3cb14a40e1882),(271,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step15642 : Forces 13 101 8 [1,0,0,3,7,0,4,0,0,5,6,2] [] Required := by
  refine priced 9998 [(204,p 0x1964a41c89062883106962882),(102,p 0x1964a41c89062873106962882),(306,p 0x1964a41c89062873105962882),(204,p 0x195c941c89062873105962882),(102,p 0x194c841c89062873105962882),(204,p 0x194c841c88e62873105922082),(715,p 0x26421018c60a1082)] ?_
  decide +kernel

theorem step15643 : Forces 13 101 8 [1,0,0,3,0,7,4,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step15644 : Forces 13 101 8 [1,0,0,3,0,0,4,7,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step15645 : Forces 13 101 8 [1,0,0,3,0,0,4,0,7,5,6,2] [] Required := by
  refine priced 4 [(2,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step7196 : Forces 13 101 7 [1,0,0,3,0,0,4,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step15639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15640⟩, step15641⟩, True.intro⟩, step15642⟩, step15643⟩, True.intro⟩, step15644⟩, step15645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2877 : Forces 13 101 6 [1,0,0,3,0,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7190⟩, step7191⟩, True.intro⟩, step7192⟩, step7193⟩, True.intro⟩, step7194⟩, step7195⟩, True.intro⟩, step7196⟩, True.intro⟩
  decide +kernel

end Pure13L101
