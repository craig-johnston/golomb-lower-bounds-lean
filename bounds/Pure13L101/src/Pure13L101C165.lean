import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24356 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step24357 : Forces 13 101 9 [1,2,8,7,0,0,6,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step54642 : Forces 13 101 10 [1,2,0,7,8,0,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step54643 : Forces 13 101 10 [1,2,9,7,8,0,6,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step54644 : Forces 13 101 10 [1,2,0,7,8,9,6,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54645 : Forces 13 101 10 [1,2,0,7,8,0,6,9,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step54646 : Forces 13 101 10 [1,2,0,7,8,0,6,0,9,5,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105698 : Forces 13 101 11 [1,2,0,7,8,0,6,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105699 : Forces 13 101 11 [1,2,10,7,8,0,6,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105700 : Forces 13 101 11 [1,2,0,7,8,10,6,0,0,5,9,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step105701 : Forces 13 101 11 [1,2,0,7,8,0,6,10,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step105702 : Forces 13 101 11 [1,2,0,7,8,0,6,0,10,5,9,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54647 : Forces 13 101 10 [1,2,0,7,8,0,6,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step105698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105699⟩, True.intro⟩, True.intro⟩, step105700⟩, True.intro⟩, step105701⟩, step105702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24358 : Forces 13 101 9 [1,2,0,7,8,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54643⟩, True.intro⟩, True.intro⟩, step54644⟩, True.intro⟩, step54645⟩, step54646⟩, True.intro⟩, step54647⟩, True.intro⟩
  decide +kernel

theorem step54648 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54649 : Forces 13 101 10 [1,2,9,7,0,8,6,0,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step105703 : Forces 13 101 11 [1,2,0,7,9,8,6,0,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step105704 : Forces 13 101 11 [1,2,10,7,9,8,6,0,0,5,0,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step105705 : Forces 13 101 11 [1,2,0,7,9,8,6,10,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105706 : Forces 13 101 11 [1,2,0,7,9,8,6,0,10,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step105707 : Forces 13 101 11 [1,2,0,7,9,8,6,0,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step54650 : Forces 13 101 10 [1,2,0,7,9,8,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step105703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105705⟩, step105706⟩, True.intro⟩, step105707⟩, True.intro⟩
  decide +kernel

theorem step105708 : Forces 13 101 11 [1,2,0,7,0,8,6,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105709 : Forces 13 101 11 [1,2,10,7,0,8,6,9,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0x3262d46494a04a4e3c52902946),(1,p 0x3262d45494a04a4e3c52902946)] ?_
  decide +kernel

theorem step105710 : Forces 13 101 11 [1,2,0,7,10,8,6,9,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105711 : Forces 13 101 11 [1,2,0,7,0,8,6,9,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105712 : Forces 13 101 11 [1,2,0,7,0,8,6,9,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step54651 : Forces 13 101 10 [1,2,0,7,0,8,6,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105709⟩, True.intro⟩, step105710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105711⟩, True.intro⟩, step105712⟩, True.intro⟩
  decide +kernel

theorem step54652 : Forces 13 101 10 [1,2,0,7,0,8,6,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54653 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step24359 : Forces 13 101 9 [1,2,0,7,0,8,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54649⟩, True.intro⟩, step54650⟩, True.intro⟩, True.intro⟩, step54651⟩, step54652⟩, True.intro⟩, step54653⟩, True.intro⟩
  decide +kernel

theorem step54654 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step54655 : Forces 13 101 10 [1,2,9,7,0,0,6,8,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step54656 : Forces 13 101 10 [1,2,0,7,9,0,6,8,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105713 : Forces 13 101 11 [1,2,0,7,0,9,6,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105714 : Forces 13 101 11 [1,2,10,7,0,9,6,8,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0x3262d46494a04a4e3c52902946),(1,p 0x3262d45494a04a4e3c52902946)] ?_
  decide +kernel

theorem step105715 : Forces 13 101 11 [1,2,0,7,10,9,6,8,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105716 : Forces 13 101 11 [1,2,0,7,0,9,6,8,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105717 : Forces 13 101 11 [1,2,0,7,0,9,6,8,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54657 : Forces 13 101 10 [1,2,0,7,0,9,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105714⟩, True.intro⟩, step105715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105716⟩, True.intro⟩, step105717⟩, True.intro⟩
  decide +kernel

theorem step54658 : Forces 13 101 10 [1,2,0,7,0,0,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54659 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step24360 : Forces 13 101 9 [1,2,0,7,0,0,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54655⟩, True.intro⟩, step54656⟩, step54657⟩, True.intro⟩, True.intro⟩, step54658⟩, True.intro⟩, step54659⟩, True.intro⟩
  decide +kernel

theorem step24361 : Forces 13 101 9 [1,2,0,7,0,0,6,0,8,5,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step54660 : Forces 13 101 10 [1,2,0,7,0,0,6,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54661 : Forces 13 101 10 [1,2,9,7,0,0,6,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105718 : Forces 13 101 11 [1,2,0,7,9,0,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105719 : Forces 13 101 11 [1,2,10,7,9,0,6,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105720 : Forces 13 101 11 [1,2,0,7,9,10,6,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105721 : Forces 13 101 11 [1,2,0,7,9,0,6,10,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step171069 : Forces 13 101 12 [1,2,0,7,9,0,6,0,10,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171070 : Forces 13 101 12 [1,2,11,7,9,0,6,0,10,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171071 : Forces 13 101 12 [1,2,0,7,9,11,6,0,10,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171072 : Forces 13 101 12 [1,2,0,7,9,0,6,11,10,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105722 : Forces 13 101 11 [1,2,0,7,9,0,6,0,10,5,8,4] [] Required := by
  refine splitGap ?_ step171069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171070⟩, True.intro⟩, True.intro⟩, step171071⟩, True.intro⟩, step171072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54662 : Forces 13 101 10 [1,2,0,7,9,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105719⟩, True.intro⟩, True.intro⟩, step105720⟩, True.intro⟩, step105721⟩, step105722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105723 : Forces 13 101 11 [1,2,0,7,0,9,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105724 : Forces 13 101 11 [1,2,10,7,0,9,6,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105725 : Forces 13 101 11 [1,2,0,7,10,9,6,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171073 : Forces 13 101 12 [1,2,0,7,0,9,6,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171074 : Forces 13 101 12 [1,2,11,7,0,9,6,10,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404917 : Forces 13 101 15 [1,2,0,7,11,9,6,10,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404918 : Forces 13 101 15 [1,2,14,7,11,9,6,10,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404919 : Forces 13 101 15 [1,2,0,7,11,9,6,10,14,5,8,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step351175 : Forces 13 101 14 [1,2,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step404917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258648 : Forces 13 101 13 [1,2,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351175
  decide +kernel

theorem step171075 : Forces 13 101 12 [1,2,0,7,11,9,6,10,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258648
  decide +kernel

theorem step171076 : Forces 13 101 12 [1,2,0,7,0,9,6,10,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105726 : Forces 13 101 11 [1,2,0,7,0,9,6,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step171073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171074⟩, True.intro⟩, step171075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105727 : Forces 13 101 11 [1,2,0,7,0,9,6,0,10,5,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54663 : Forces 13 101 10 [1,2,0,7,0,9,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105724⟩, True.intro⟩, step105725⟩, True.intro⟩, True.intro⟩, step105726⟩, step105727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105728 : Forces 13 101 11 [1,2,0,7,0,0,6,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105729 : Forces 13 101 11 [1,2,10,7,0,0,6,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105730 : Forces 13 101 11 [1,2,0,7,10,0,6,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171077 : Forces 13 101 12 [1,2,0,7,0,10,6,9,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171078 : Forces 13 101 12 [1,2,11,7,0,10,6,9,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404920 : Forces 13 101 15 [1,2,0,7,11,10,6,9,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404921 : Forces 13 101 15 [1,2,14,7,11,10,6,9,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404922 : Forces 13 101 15 [1,2,0,7,11,10,6,9,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351176 : Forces 13 101 14 [1,2,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step404920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258649 : Forces 13 101 13 [1,2,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351176
  decide +kernel

theorem step171079 : Forces 13 101 12 [1,2,0,7,11,10,6,9,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258649
  decide +kernel

theorem step171080 : Forces 13 101 12 [1,2,0,7,0,10,6,9,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105731 : Forces 13 101 11 [1,2,0,7,0,10,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step171077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171078⟩, True.intro⟩, step171079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105732 : Forces 13 101 11 [1,2,0,7,0,0,6,9,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54664 : Forces 13 101 10 [1,2,0,7,0,0,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105729⟩, True.intro⟩, step105730⟩, step105731⟩, True.intro⟩, True.intro⟩, step105732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54665 : Forces 13 101 10 [1,2,0,7,0,0,6,0,9,5,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24362 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54661⟩, True.intro⟩, step54662⟩, step54663⟩, True.intro⟩, step54664⟩, step54665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11015 : Forces 13 101 8 [1,2,0,7,0,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24357⟩, True.intro⟩, step24358⟩, step24359⟩, True.intro⟩, step24360⟩, step24361⟩, True.intro⟩, step24362⟩, True.intro⟩
  decide +kernel

theorem step24363 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step24364 : Forces 13 101 9 [1,2,8,0,7,0,6,0,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142908),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step54666 : Forces 13 101 10 [1,2,0,8,7,0,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step54667 : Forces 13 101 10 [1,2,9,8,7,0,6,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step54668 : Forces 13 101 10 [1,2,0,8,7,9,6,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54669 : Forces 13 101 10 [1,2,0,8,7,0,6,9,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step54670 : Forces 13 101 10 [1,2,0,8,7,0,6,0,9,5,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105733 : Forces 13 101 11 [1,2,0,8,7,0,6,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105734 : Forces 13 101 11 [1,2,10,8,7,0,6,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step171081 : Forces 13 101 12 [1,2,0,8,7,10,6,0,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step171082 : Forces 13 101 12 [1,2,11,8,7,10,6,0,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step171083 : Forces 13 101 12 [1,2,0,8,7,10,6,11,0,5,9,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step171084 : Forces 13 101 12 [1,2,0,8,7,10,6,0,11,5,9,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step105735 : Forces 13 101 11 [1,2,0,8,7,10,6,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step171081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171083⟩, step171084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105736 : Forces 13 101 11 [1,2,0,8,7,0,6,10,0,5,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step105737 : Forces 13 101 11 [1,2,0,8,7,0,6,0,10,5,9,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54671 : Forces 13 101 10 [1,2,0,8,7,0,6,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step105733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105734⟩, True.intro⟩, True.intro⟩, step105735⟩, True.intro⟩, step105736⟩, step105737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24365 : Forces 13 101 9 [1,2,0,8,7,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54667⟩, True.intro⟩, True.intro⟩, step54668⟩, True.intro⟩, step54669⟩, step54670⟩, True.intro⟩, step54671⟩, True.intro⟩
  decide +kernel

theorem step54672 : Forces 13 101 10 [1,2,0,0,7,8,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54673 : Forces 13 101 10 [1,2,9,0,7,8,6,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step54674 : Forces 13 101 10 [1,2,0,9,7,8,6,0,0,5,0,4] [] Required := by
  refine priced 9999 [(256,p 0x3262d4659310714830a41442083c718838c2),(513,p 0x19316a32a948388418420a2c518828c2),(257,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step54675 : Forces 13 101 10 [1,2,0,0,7,8,6,9,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54676 : Forces 13 101 10 [1,2,0,0,7,8,6,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54677 : Forces 13 101 10 [1,2,0,0,7,8,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step24366 : Forces 13 101 9 [1,2,0,0,7,8,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54673⟩, step54674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54675⟩, step54676⟩, True.intro⟩, step54677⟩, True.intro⟩
  decide +kernel

theorem step54678 : Forces 13 101 10 [1,2,0,0,7,0,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step54679 : Forces 13 101 10 [1,2,9,0,7,0,6,8,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c63142108),(1,p 0x64c5a84a523c63142108)] ?_
  decide +kernel

theorem step54680 : Forces 13 101 10 [1,2,0,9,7,0,6,8,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54681 : Forces 13 101 10 [1,2,0,0,7,9,6,8,0,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x19316a325a5029271293112c518828c2),(666,p 0x64c5a8a92940b1c318818c2),(667,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step54682 : Forces 13 101 10 [1,2,0,0,7,0,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54683 : Forces 13 101 10 [1,2,0,0,7,0,6,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step24367 : Forces 13 101 9 [1,2,0,0,7,0,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54679⟩, step54680⟩, True.intro⟩, step54681⟩, True.intro⟩, True.intro⟩, step54682⟩, True.intro⟩, step54683⟩, True.intro⟩
  decide +kernel

theorem step54684 : Forces 13 101 10 [1,2,0,0,7,0,6,0,8,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54685 : Forces 13 101 10 [1,2,9,0,7,0,6,0,8,5,0,4] [] Required := by
  refine priced 10003 [(233,p 0x3262d431692a520e4c831478a41852082902),(387,p 0x3262d431692a4a0e44731468a41852082902),(698,p 0x3262d431692a4a0e44731458841842082102),(698,p 0x192d6a22420e3c63142108)] ?_
  decide +kernel

theorem step54686 : Forces 13 101 10 [1,2,0,9,7,0,6,0,8,5,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105738 : Forces 13 101 11 [1,2,0,0,7,9,6,0,8,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105739 : Forces 13 101 11 [1,2,10,0,7,9,6,0,8,5,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step105740 : Forces 13 101 11 [1,2,0,10,7,9,6,0,8,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105741 : Forces 13 101 11 [1,2,0,0,7,9,6,10,8,5,0,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105742 : Forces 13 101 11 [1,2,0,0,7,9,6,0,8,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54687 : Forces 13 101 10 [1,2,0,0,7,9,6,0,8,5,0,4] [] Required := by
  refine splitGap ?_ step105738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105739⟩, step105740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105741⟩, True.intro⟩, True.intro⟩, step105742⟩, True.intro⟩
  decide +kernel

theorem step54688 : Forces 13 101 10 [1,2,0,0,7,0,6,9,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54689 : Forces 13 101 10 [1,2,0,0,7,0,6,0,8,5,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24368 : Forces 13 101 9 [1,2,0,0,7,0,6,0,8,5,0,4] [] Required := by
  refine splitGap ?_ step54684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54685⟩, step54686⟩, True.intro⟩, step54687⟩, True.intro⟩, step54688⟩, True.intro⟩, True.intro⟩, step54689⟩, True.intro⟩
  decide +kernel

theorem step54690 : Forces 13 101 10 [1,2,0,0,7,0,6,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54691 : Forces 13 101 10 [1,2,9,0,7,0,6,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105743 : Forces 13 101 11 [1,2,0,9,7,0,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105744 : Forces 13 101 11 [1,2,10,9,7,0,6,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105745 : Forces 13 101 11 [1,2,0,9,7,10,6,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105746 : Forces 13 101 11 [1,2,0,9,7,0,6,10,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step171085 : Forces 13 101 12 [1,2,0,9,7,0,6,0,10,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171086 : Forces 13 101 12 [1,2,11,9,7,0,6,0,10,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171087 : Forces 13 101 12 [1,2,0,9,7,11,6,0,10,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171088 : Forces 13 101 12 [1,2,0,9,7,0,6,11,10,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105747 : Forces 13 101 11 [1,2,0,9,7,0,6,0,10,5,8,4] [] Required := by
  refine splitGap ?_ step171085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171086⟩, True.intro⟩, True.intro⟩, step171087⟩, True.intro⟩, step171088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54692 : Forces 13 101 10 [1,2,0,9,7,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105744⟩, True.intro⟩, True.intro⟩, step105745⟩, True.intro⟩, step105746⟩, step105747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105748 : Forces 13 101 11 [1,2,0,0,7,9,6,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step105749 : Forces 13 101 11 [1,2,10,0,7,9,6,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105750 : Forces 13 101 11 [1,2,0,10,7,9,6,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step105751 : Forces 13 101 11 [1,2,0,0,7,9,6,10,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105752 : Forces 13 101 11 [1,2,0,0,7,9,6,0,10,5,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54693 : Forces 13 101 10 [1,2,0,0,7,9,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105749⟩, step105750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105751⟩, step105752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105753 : Forces 13 101 11 [1,2,0,0,7,0,6,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105754 : Forces 13 101 11 [1,2,10,0,7,0,6,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105755 : Forces 13 101 11 [1,2,0,10,7,0,6,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step105756 : Forces 13 101 11 [1,2,0,0,7,10,6,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105757 : Forces 13 101 11 [1,2,0,0,7,0,6,9,10,5,8,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54694 : Forces 13 101 10 [1,2,0,0,7,0,6,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105754⟩, step105755⟩, True.intro⟩, step105756⟩, True.intro⟩, True.intro⟩, step105757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105758 : Forces 13 101 11 [1,2,0,0,7,0,6,0,9,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105759 : Forces 13 101 11 [1,2,10,0,7,0,6,0,9,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105760 : Forces 13 101 11 [1,2,0,10,7,0,6,0,9,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step105761 : Forces 13 101 11 [1,2,0,0,7,10,6,0,9,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105762 : Forces 13 101 11 [1,2,0,0,7,0,6,10,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54695 : Forces 13 101 10 [1,2,0,0,7,0,6,0,9,5,8,4] [] Required := by
  refine splitGap ?_ step105758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105759⟩, step105760⟩, True.intro⟩, step105761⟩, True.intro⟩, step105762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24369 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54691⟩, step54692⟩, True.intro⟩, step54693⟩, True.intro⟩, step54694⟩, step54695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11016 : Forces 13 101 8 [1,2,0,0,7,0,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24364⟩, step24365⟩, True.intro⟩, step24366⟩, True.intro⟩, step24367⟩, step24368⟩, True.intro⟩, step24369⟩, True.intro⟩
  decide +kernel

theorem step24370 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step24371 : Forces 13 101 9 [1,2,8,0,0,7,6,0,0,5,0,4] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step54696 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54697 : Forces 13 101 10 [1,2,9,8,0,7,6,0,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step105763 : Forces 13 101 11 [1,2,0,8,9,7,6,0,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step105764 : Forces 13 101 11 [1,2,10,8,9,7,6,0,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105765 : Forces 13 101 11 [1,2,0,8,9,7,6,10,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105766 : Forces 13 101 11 [1,2,0,8,9,7,6,0,10,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step171089 : Forces 13 101 12 [1,2,0,8,9,7,6,0,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step171090 : Forces 13 101 12 [1,2,11,8,9,7,6,0,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step171091 : Forces 13 101 12 [1,2,0,8,9,7,6,11,0,5,10,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step171092 : Forces 13 101 12 [1,2,0,8,9,7,6,0,11,5,10,4] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step105767 : Forces 13 101 11 [1,2,0,8,9,7,6,0,0,5,10,4] [] Required := by
  refine splitGap ?_ step171089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171091⟩, step171092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54698 : Forces 13 101 10 [1,2,0,8,9,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step105763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105765⟩, step105766⟩, True.intro⟩, step105767⟩, True.intro⟩
  decide +kernel

theorem step105768 : Forces 13 101 11 [1,2,0,8,0,7,6,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105769 : Forces 13 101 11 [1,2,10,8,0,7,6,9,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105770 : Forces 13 101 11 [1,2,0,8,10,7,6,9,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105771 : Forces 13 101 11 [1,2,0,8,0,7,6,9,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105772 : Forces 13 101 11 [1,2,0,8,0,7,6,9,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54699 : Forces 13 101 10 [1,2,0,8,0,7,6,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105769⟩, True.intro⟩, step105770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105771⟩, True.intro⟩, step105772⟩, True.intro⟩
  decide +kernel

theorem step54700 : Forces 13 101 10 [1,2,0,8,0,7,6,0,9,5,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step54701 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24372 : Forces 13 101 9 [1,2,0,8,0,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54697⟩, True.intro⟩, step54698⟩, True.intro⟩, True.intro⟩, step54699⟩, step54700⟩, True.intro⟩, step54701⟩, True.intro⟩
  decide +kernel

theorem step54702 : Forces 13 101 10 [1,2,0,0,8,7,6,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54703 : Forces 13 101 10 [1,2,9,0,8,7,6,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step105773 : Forces 13 101 11 [1,2,0,9,8,7,6,0,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step105774 : Forces 13 101 11 [1,2,10,9,8,7,6,0,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105775 : Forces 13 101 11 [1,2,0,9,8,7,6,10,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105776 : Forces 13 101 11 [1,2,0,9,8,7,6,0,10,5,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step105777 : Forces 13 101 11 [1,2,0,9,8,7,6,0,0,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54704 : Forces 13 101 10 [1,2,0,9,8,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step105773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105775⟩, step105776⟩, True.intro⟩, step105777⟩, True.intro⟩
  decide +kernel

theorem step54705 : Forces 13 101 10 [1,2,0,0,8,7,6,9,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step105778 : Forces 13 101 11 [1,2,0,0,8,7,6,0,9,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105779 : Forces 13 101 11 [1,2,10,0,8,7,6,0,9,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105780 : Forces 13 101 11 [1,2,0,10,8,7,6,0,9,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105781 : Forces 13 101 11 [1,2,0,0,8,7,6,10,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step105782 : Forces 13 101 11 [1,2,0,0,8,7,6,0,9,5,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step54706 : Forces 13 101 10 [1,2,0,0,8,7,6,0,9,5,0,4] [] Required := by
  refine splitGap ?_ step105778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105779⟩, step105780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105781⟩, True.intro⟩, True.intro⟩, step105782⟩, True.intro⟩
  decide +kernel

theorem step54707 : Forces 13 101 10 [1,2,0,0,8,7,6,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24373 : Forces 13 101 9 [1,2,0,0,8,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54703⟩, step54704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54705⟩, step54706⟩, True.intro⟩, step54707⟩, True.intro⟩
  decide +kernel

theorem step54708 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54709 : Forces 13 101 10 [1,2,9,0,0,7,6,8,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105783 : Forces 13 101 11 [1,2,0,9,0,7,6,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105784 : Forces 13 101 11 [1,2,10,9,0,7,6,8,0,5,0,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step105785 : Forces 13 101 11 [1,2,0,9,10,7,6,8,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105786 : Forces 13 101 11 [1,2,0,9,0,7,6,8,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step105787 : Forces 13 101 11 [1,2,0,9,0,7,6,8,0,5,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step54710 : Forces 13 101 10 [1,2,0,9,0,7,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105784⟩, True.intro⟩, step105785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105786⟩, True.intro⟩, step105787⟩, True.intro⟩
  decide +kernel

theorem step54711 : Forces 13 101 10 [1,2,0,0,9,7,6,8,0,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x19316a325a5029271293112c518828c2),(666,p 0x64c5a8a92940b1c318818c2),(667,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step54712 : Forces 13 101 10 [1,2,0,0,0,7,6,8,9,5,0,4] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step54713 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24374 : Forces 13 101 9 [1,2,0,0,0,7,6,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54709⟩, step54710⟩, step54711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54712⟩, True.intro⟩, step54713⟩, True.intro⟩
  decide +kernel

theorem step24375 : Forces 13 101 9 [1,2,0,0,0,7,6,0,8,5,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step24376 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step11017 : Forces 13 101 8 [1,2,0,0,0,7,6,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24371⟩, step24372⟩, step24373⟩, True.intro⟩, True.intro⟩, step24374⟩, step24375⟩, True.intro⟩, step24376⟩, True.intro⟩
  decide +kernel

end Pure13L101
