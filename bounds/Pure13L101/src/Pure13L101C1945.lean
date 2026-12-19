import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46619 : Forces 13 101 9 [3,1,0,7,0,0,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46620 : Forces 13 101 9 [3,1,8,7,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step95611 : Forces 13 101 10 [3,1,0,7,8,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95612 : Forces 13 101 10 [3,1,9,7,8,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step95613 : Forces 13 101 10 [3,1,0,7,8,9,5,0,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a32a948388418420a2c518820c2)] ?_
  decide +kernel

theorem step95614 : Forces 13 101 10 [3,1,0,7,8,0,5,9,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95615 : Forces 13 101 10 [3,1,0,7,8,0,5,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step95616 : Forces 13 101 10 [3,1,0,7,8,0,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step46621 : Forces 13 101 9 [3,1,0,7,8,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95612⟩, True.intro⟩, True.intro⟩, step95613⟩, True.intro⟩, step95614⟩, step95615⟩, True.intro⟩, step95616⟩, True.intro⟩
  decide +kernel

theorem step95617 : Forces 13 101 10 [3,1,0,7,0,8,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95618 : Forces 13 101 10 [3,1,9,7,0,8,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step160107 : Forces 13 101 11 [3,1,0,7,9,8,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step160108 : Forces 13 101 11 [3,1,10,7,9,8,5,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step160109 : Forces 13 101 11 [3,1,0,7,9,8,5,10,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160110 : Forces 13 101 11 [3,1,0,7,9,8,5,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step160111 : Forces 13 101 11 [3,1,0,7,9,8,5,0,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step95619 : Forces 13 101 10 [3,1,0,7,9,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step160107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160109⟩, step160110⟩, True.intro⟩, step160111⟩, True.intro⟩
  decide +kernel

theorem step160112 : Forces 13 101 11 [3,1,0,7,0,8,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160113 : Forces 13 101 11 [3,1,10,7,0,8,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160114 : Forces 13 101 11 [3,1,0,7,10,8,5,9,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160115 : Forces 13 101 11 [3,1,0,7,0,8,5,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step244458 : Forces 13 101 12 [3,1,0,7,0,8,5,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244459 : Forces 13 101 12 [3,1,11,7,0,8,5,9,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244460 : Forces 13 101 12 [3,1,0,7,11,8,5,9,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244461 : Forces 13 101 12 [3,1,0,7,0,8,5,9,11,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step160116 : Forces 13 101 11 [3,1,0,7,0,8,5,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step244458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244459⟩, True.intro⟩, step244460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95620 : Forces 13 101 10 [3,1,0,7,0,8,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step160112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160113⟩, True.intro⟩, step160114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160115⟩, True.intro⟩, step160116⟩, True.intro⟩
  decide +kernel

theorem step95621 : Forces 13 101 10 [3,1,0,7,0,8,5,0,9,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step160117 : Forces 13 101 11 [3,1,0,7,0,8,5,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step160118 : Forces 13 101 11 [3,1,10,7,0,8,5,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160119 : Forces 13 101 11 [3,1,0,7,10,8,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160120 : Forces 13 101 11 [3,1,0,7,0,8,5,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160121 : Forces 13 101 11 [3,1,0,7,0,8,5,0,10,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95622 : Forces 13 101 10 [3,1,0,7,0,8,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step160117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160118⟩, True.intro⟩, step160119⟩, True.intro⟩, True.intro⟩, step160120⟩, step160121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46622 : Forces 13 101 9 [3,1,0,7,0,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95618⟩, True.intro⟩, step95619⟩, True.intro⟩, True.intro⟩, step95620⟩, step95621⟩, True.intro⟩, step95622⟩, True.intro⟩
  decide +kernel

theorem step95623 : Forces 13 101 10 [3,1,0,7,0,0,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95624 : Forces 13 101 10 [3,1,9,7,0,0,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95625 : Forces 13 101 10 [3,1,0,7,9,0,5,8,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160122 : Forces 13 101 11 [3,1,0,7,0,9,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160123 : Forces 13 101 11 [3,1,10,7,0,9,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step160124 : Forces 13 101 11 [3,1,0,7,10,9,5,8,0,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step160125 : Forces 13 101 11 [3,1,0,7,0,9,5,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step244462 : Forces 13 101 12 [3,1,0,7,0,9,5,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step244463 : Forces 13 101 12 [3,1,11,7,0,9,5,8,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step244464 : Forces 13 101 12 [3,1,0,7,11,9,5,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step244465 : Forces 13 101 12 [3,1,0,7,0,9,5,8,11,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step160126 : Forces 13 101 11 [3,1,0,7,0,9,5,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step244462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244463⟩, True.intro⟩, step244464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95626 : Forces 13 101 10 [3,1,0,7,0,9,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step160122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160123⟩, True.intro⟩, step160124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160125⟩, True.intro⟩, step160126⟩, True.intro⟩
  decide +kernel

theorem step95627 : Forces 13 101 10 [3,1,0,7,0,0,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160127 : Forces 13 101 11 [3,1,0,7,0,0,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160128 : Forces 13 101 11 [3,1,10,7,0,0,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160129 : Forces 13 101 11 [3,1,0,7,10,0,5,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160130 : Forces 13 101 11 [3,1,0,7,0,10,5,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160131 : Forces 13 101 11 [3,1,0,7,0,0,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step95628 : Forces 13 101 10 [3,1,0,7,0,0,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step160127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160128⟩, True.intro⟩, step160129⟩, step160130⟩, True.intro⟩, True.intro⟩, step160131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46623 : Forces 13 101 9 [3,1,0,7,0,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95624⟩, True.intro⟩, step95625⟩, step95626⟩, True.intro⟩, True.intro⟩, step95627⟩, True.intro⟩, step95628⟩, True.intro⟩
  decide +kernel

theorem step46624 : Forces 13 101 9 [3,1,0,7,0,0,5,0,8,6,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95629 : Forces 13 101 10 [3,1,0,7,0,0,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step95630 : Forces 13 101 10 [3,1,9,7,0,0,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95631 : Forces 13 101 10 [3,1,0,7,9,0,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step95632 : Forces 13 101 10 [3,1,0,7,0,9,5,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step95633 : Forces 13 101 10 [3,1,0,7,0,0,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step95634 : Forces 13 101 10 [3,1,0,7,0,0,5,0,9,6,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step46625 : Forces 13 101 9 [3,1,0,7,0,0,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95630⟩, True.intro⟩, step95631⟩, step95632⟩, True.intro⟩, step95633⟩, step95634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20389 : Forces 13 101 8 [3,1,0,7,0,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46620⟩, True.intro⟩, step46621⟩, step46622⟩, True.intro⟩, step46623⟩, step46624⟩, True.intro⟩, step46625⟩, True.intro⟩
  decide +kernel

theorem step46626 : Forces 13 101 9 [3,1,0,0,7,0,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46627 : Forces 13 101 9 [3,1,8,0,7,0,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step95635 : Forces 13 101 10 [3,1,0,8,7,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95636 : Forces 13 101 10 [3,1,9,8,7,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step95637 : Forces 13 101 10 [3,1,0,8,7,9,5,0,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a32a948388418420a2c518820c2)] ?_
  decide +kernel

theorem step95638 : Forces 13 101 10 [3,1,0,8,7,0,5,9,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95639 : Forces 13 101 10 [3,1,0,8,7,0,5,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step95640 : Forces 13 101 10 [3,1,0,8,7,0,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step46628 : Forces 13 101 9 [3,1,0,8,7,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95636⟩, True.intro⟩, True.intro⟩, step95637⟩, True.intro⟩, step95638⟩, step95639⟩, True.intro⟩, step95640⟩, True.intro⟩
  decide +kernel

theorem step95641 : Forces 13 101 10 [3,1,0,0,7,8,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step95642 : Forces 13 101 10 [3,1,9,0,7,8,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95643 : Forces 13 101 10 [3,1,0,9,7,8,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a32a948388418420a2c518820c2),(1,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step95644 : Forces 13 101 10 [3,1,0,0,7,8,5,9,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95645 : Forces 13 101 10 [3,1,0,0,7,8,5,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step95646 : Forces 13 101 10 [3,1,0,0,7,8,5,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step46629 : Forces 13 101 9 [3,1,0,0,7,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95642⟩, step95643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95644⟩, step95645⟩, True.intro⟩, step95646⟩, True.intro⟩
  decide +kernel

theorem step95647 : Forces 13 101 10 [3,1,0,0,7,0,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95648 : Forces 13 101 10 [3,1,9,0,7,0,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95649 : Forces 13 101 10 [3,1,0,9,7,0,5,8,0,6,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95650 : Forces 13 101 10 [3,1,0,0,7,9,5,8,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95651 : Forces 13 101 10 [3,1,0,0,7,0,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160132 : Forces 13 101 11 [3,1,0,0,7,0,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160133 : Forces 13 101 11 [3,1,10,0,7,0,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160134 : Forces 13 101 11 [3,1,0,10,7,0,5,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160135 : Forces 13 101 11 [3,1,0,0,7,10,5,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160136 : Forces 13 101 11 [3,1,0,0,7,0,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step95652 : Forces 13 101 10 [3,1,0,0,7,0,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step160132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160133⟩, step160134⟩, True.intro⟩, step160135⟩, True.intro⟩, True.intro⟩, step160136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46630 : Forces 13 101 9 [3,1,0,0,7,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95648⟩, step95649⟩, True.intro⟩, step95650⟩, True.intro⟩, True.intro⟩, step95651⟩, True.intro⟩, step95652⟩, True.intro⟩
  decide +kernel

theorem step95653 : Forces 13 101 10 [3,1,0,0,7,0,5,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95654 : Forces 13 101 10 [3,1,9,0,7,0,5,0,8,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d431692a520e44831468a41852082902),(238,p 0x3262d431692a520e44731468a41852082902),(119,p 0x3262d431692a520e44731458a41852082102),(238,p 0x3262d431692a4a0e44731458a41852082102),(1072,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step95655 : Forces 13 101 10 [3,1,0,9,7,0,5,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step95656 : Forces 13 101 10 [3,1,0,0,7,9,5,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step95657 : Forces 13 101 10 [3,1,0,0,7,0,5,9,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step160137 : Forces 13 101 11 [3,1,0,0,7,0,5,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step160138 : Forces 13 101 11 [3,1,10,0,7,0,5,0,8,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160139 : Forces 13 101 11 [3,1,0,10,7,0,5,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160140 : Forces 13 101 11 [3,1,0,0,7,10,5,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160141 : Forces 13 101 11 [3,1,0,0,7,0,5,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step95658 : Forces 13 101 10 [3,1,0,0,7,0,5,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step160137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160138⟩, step160139⟩, True.intro⟩, step160140⟩, True.intro⟩, step160141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46631 : Forces 13 101 9 [3,1,0,0,7,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step95653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95654⟩, step95655⟩, True.intro⟩, step95656⟩, True.intro⟩, step95657⟩, True.intro⟩, True.intro⟩, step95658⟩, True.intro⟩
  decide +kernel

theorem step95659 : Forces 13 101 10 [3,1,0,0,7,0,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95660 : Forces 13 101 10 [3,1,9,0,7,0,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95661 : Forces 13 101 10 [3,1,0,9,7,0,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step95662 : Forces 13 101 10 [3,1,0,0,7,9,5,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step95663 : Forces 13 101 10 [3,1,0,0,7,0,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step244466 : Forces 13 101 12 [3,1,0,0,7,0,5,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244467 : Forces 13 101 12 [3,1,11,0,7,0,5,0,9,6,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step340517 : Forces 13 101 13 [3,1,0,11,7,0,5,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340518 : Forces 13 101 13 [3,1,12,11,7,0,5,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step340519 : Forces 13 101 13 [3,1,0,11,7,12,5,0,9,6,8,2] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step340520 : Forces 13 101 13 [3,1,0,11,7,0,5,12,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step244468 : Forces 13 101 12 [3,1,0,11,7,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step340517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340518⟩, True.intro⟩, True.intro⟩, step340519⟩, True.intro⟩, step340520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244469 : Forces 13 101 12 [3,1,0,0,7,11,5,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step244470 : Forces 13 101 12 [3,1,0,0,7,0,5,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step160142 : Forces 13 101 11 [3,1,0,0,7,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step244466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244467⟩, step244468⟩, True.intro⟩, step244469⟩, True.intro⟩, step244470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95664 : Forces 13 101 10 [3,1,0,0,7,0,5,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160142
  decide +kernel

theorem step46632 : Forces 13 101 9 [3,1,0,0,7,0,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95660⟩, step95661⟩, True.intro⟩, step95662⟩, True.intro⟩, step95663⟩, step95664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20390 : Forces 13 101 8 [3,1,0,0,7,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46627⟩, step46628⟩, True.intro⟩, step46629⟩, True.intro⟩, step46630⟩, step46631⟩, True.intro⟩, step46632⟩, True.intro⟩
  decide +kernel

theorem step46633 : Forces 13 101 9 [3,1,0,0,0,7,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step46634 : Forces 13 101 9 [3,1,8,0,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step95665 : Forces 13 101 10 [3,1,0,8,0,7,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95666 : Forces 13 101 10 [3,1,9,8,0,7,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step160143 : Forces 13 101 11 [3,1,0,8,9,7,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step160144 : Forces 13 101 11 [3,1,10,8,9,7,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step160145 : Forces 13 101 11 [3,1,0,8,9,7,5,10,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160146 : Forces 13 101 11 [3,1,0,8,9,7,5,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step160147 : Forces 13 101 11 [3,1,0,8,9,7,5,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95667 : Forces 13 101 10 [3,1,0,8,9,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step160143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160145⟩, step160146⟩, True.intro⟩, step160147⟩, True.intro⟩
  decide +kernel

theorem step160148 : Forces 13 101 11 [3,1,0,8,0,7,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160149 : Forces 13 101 11 [3,1,10,8,0,7,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160150 : Forces 13 101 11 [3,1,0,8,10,7,5,9,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160151 : Forces 13 101 11 [3,1,0,8,0,7,5,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160152 : Forces 13 101 11 [3,1,0,8,0,7,5,9,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95668 : Forces 13 101 10 [3,1,0,8,0,7,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step160148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160149⟩, True.intro⟩, step160150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160151⟩, True.intro⟩, step160152⟩, True.intro⟩
  decide +kernel

theorem step95669 : Forces 13 101 10 [3,1,0,8,0,7,5,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step160153 : Forces 13 101 11 [3,1,0,8,0,7,5,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step160154 : Forces 13 101 11 [3,1,10,8,0,7,5,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160155 : Forces 13 101 11 [3,1,0,8,10,7,5,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160156 : Forces 13 101 11 [3,1,0,8,0,7,5,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160157 : Forces 13 101 11 [3,1,0,8,0,7,5,0,10,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step95670 : Forces 13 101 10 [3,1,0,8,0,7,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step160153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160154⟩, True.intro⟩, step160155⟩, True.intro⟩, True.intro⟩, step160156⟩, step160157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46635 : Forces 13 101 9 [3,1,0,8,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step95665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95666⟩, True.intro⟩, step95667⟩, True.intro⟩, True.intro⟩, step95668⟩, step95669⟩, True.intro⟩, step95670⟩, True.intro⟩
  decide +kernel

theorem step46636 : Forces 13 101 9 [3,1,0,0,8,7,5,0,0,6,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95671 : Forces 13 101 10 [3,1,0,0,0,7,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95672 : Forces 13 101 10 [3,1,9,0,0,7,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step160158 : Forces 13 101 11 [3,1,0,9,0,7,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160159 : Forces 13 101 11 [3,1,10,9,0,7,5,8,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step160160 : Forces 13 101 11 [3,1,0,9,10,7,5,8,0,6,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step160161 : Forces 13 101 11 [3,1,0,9,0,7,5,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160162 : Forces 13 101 11 [3,1,0,9,0,7,5,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95673 : Forces 13 101 10 [3,1,0,9,0,7,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step160158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160159⟩, True.intro⟩, step160160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160161⟩, True.intro⟩, step160162⟩, True.intro⟩
  decide +kernel

theorem step95674 : Forces 13 101 10 [3,1,0,0,9,7,5,8,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95675 : Forces 13 101 10 [3,1,0,0,0,7,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step160163 : Forces 13 101 11 [3,1,0,0,0,7,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step160164 : Forces 13 101 11 [3,1,10,0,0,7,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step430368 : Forces 13 101 15 [3,1,0,10,0,7,5,8,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430369 : Forces 13 101 15 [3,1,14,10,0,7,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step449021 : Forces 13 101 17 [3,1,0,10,14,7,5,8,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449022 : Forces 13 101 17 [3,1,16,10,14,7,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449023 : Forces 13 101 17 [3,1,0,10,14,7,5,8,16,6,9,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step443682 : Forces 13 101 16 [3,1,0,10,14,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step449021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430370 : Forces 13 101 15 [3,1,0,10,14,7,5,8,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step443682
  decide +kernel

theorem step430371 : Forces 13 101 15 [3,1,0,10,0,7,5,8,14,6,9,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step399357 : Forces 13 101 14 [3,1,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step430368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430369⟩, True.intro⟩, step430370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340521 : Forces 13 101 13 [3,1,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step399357
  decide +kernel

theorem step244471 : Forces 13 101 12 [3,1,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step340521
  decide +kernel

theorem step160165 : Forces 13 101 11 [3,1,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step244471
  decide +kernel

theorem step160166 : Forces 13 101 11 [3,1,0,0,10,7,5,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160167 : Forces 13 101 11 [3,1,0,0,0,7,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step95676 : Forces 13 101 10 [3,1,0,0,0,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step160163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160164⟩, step160165⟩, step160166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46637 : Forces 13 101 9 [3,1,0,0,0,7,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step95671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95672⟩, step95673⟩, step95674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95675⟩, True.intro⟩, step95676⟩, True.intro⟩
  decide +kernel

theorem step95677 : Forces 13 101 10 [3,1,0,0,0,7,5,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95678 : Forces 13 101 10 [3,1,9,0,0,7,5,0,8,6,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95679 : Forces 13 101 10 [3,1,0,9,0,7,5,0,8,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step160168 : Forces 13 101 11 [3,1,0,0,9,7,5,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step160169 : Forces 13 101 11 [3,1,10,0,9,7,5,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step160170 : Forces 13 101 11 [3,1,0,10,9,7,5,0,8,6,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step160171 : Forces 13 101 11 [3,1,0,0,9,7,5,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step160172 : Forces 13 101 11 [3,1,0,0,9,7,5,0,8,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step95680 : Forces 13 101 10 [3,1,0,0,9,7,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step160168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160169⟩, step160170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160171⟩, True.intro⟩, True.intro⟩, step160172⟩, True.intro⟩
  decide +kernel

theorem step95681 : Forces 13 101 10 [3,1,0,0,0,7,5,9,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step95682 : Forces 13 101 10 [3,1,0,0,0,7,5,0,8,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46638 : Forces 13 101 9 [3,1,0,0,0,7,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step95677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95678⟩, step95679⟩, step95680⟩, True.intro⟩, True.intro⟩, step95681⟩, True.intro⟩, True.intro⟩, step95682⟩, True.intro⟩
  decide +kernel

theorem step95683 : Forces 13 101 10 [3,1,0,0,0,7,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step95684 : Forces 13 101 10 [3,1,9,0,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244472 : Forces 13 101 12 [3,1,0,9,0,7,5,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step244473 : Forces 13 101 12 [3,1,11,9,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step399358 : Forces 13 101 14 [3,1,0,9,11,7,5,0,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step399359 : Forces 13 101 14 [3,1,13,9,11,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step399360 : Forces 13 101 14 [3,1,0,9,11,7,5,13,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step399361 : Forces 13 101 14 [3,1,0,9,11,7,5,0,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step340522 : Forces 13 101 13 [3,1,0,9,11,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step399358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399360⟩, step399361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244474 : Forces 13 101 12 [3,1,0,9,11,7,5,0,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step340522
  decide +kernel

theorem step244475 : Forces 13 101 12 [3,1,0,9,0,7,5,11,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step244476 : Forces 13 101 12 [3,1,0,9,0,7,5,0,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step160173 : Forces 13 101 11 [3,1,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step244472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244473⟩, True.intro⟩, step244474⟩, True.intro⟩, True.intro⟩, step244475⟩, step244476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95685 : Forces 13 101 10 [3,1,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160173
  decide +kernel

theorem step95686 : Forces 13 101 10 [3,1,0,0,9,7,5,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step95687 : Forces 13 101 10 [3,1,0,0,0,7,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step95688 : Forces 13 101 10 [3,1,0,0,0,7,5,0,9,6,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46639 : Forces 13 101 9 [3,1,0,0,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step95683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95684⟩, step95685⟩, step95686⟩, True.intro⟩, True.intro⟩, step95687⟩, step95688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20391 : Forces 13 101 8 [3,1,0,0,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step46633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46634⟩, step46635⟩, step46636⟩, True.intro⟩, True.intro⟩, step46637⟩, step46638⟩, True.intro⟩, step46639⟩, True.intro⟩
  decide +kernel

end Pure13L101
