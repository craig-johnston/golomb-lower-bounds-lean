import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47119 : Forces 13 101 9 [3,1,0,7,0,0,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47120 : Forces 13 101 9 [3,1,8,7,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step96657 : Forces 13 101 10 [3,1,0,7,8,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96658 : Forces 13 101 10 [3,1,9,7,8,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step96659 : Forces 13 101 10 [3,1,0,7,8,9,6,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96660 : Forces 13 101 10 [3,1,0,7,8,0,6,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96661 : Forces 13 101 10 [3,1,0,7,8,0,6,0,9,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d4316932520e4c831439882c518828c2),(541,p 0x3262d431692a520e44731439882c518820c2),(540,p 0x3262d431692a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step161608 : Forces 13 101 11 [3,1,0,7,8,0,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161609 : Forces 13 101 11 [3,1,10,7,8,0,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161610 : Forces 13 101 11 [3,1,0,7,8,10,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161611 : Forces 13 101 11 [3,1,0,7,8,0,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161612 : Forces 13 101 11 [3,1,0,7,8,0,6,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step96662 : Forces 13 101 10 [3,1,0,7,8,0,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161609⟩, True.intro⟩, True.intro⟩, step161610⟩, True.intro⟩, step161611⟩, step161612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47121 : Forces 13 101 9 [3,1,0,7,8,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96658⟩, True.intro⟩, True.intro⟩, step96659⟩, True.intro⟩, step96660⟩, step96661⟩, True.intro⟩, step96662⟩, True.intro⟩
  decide +kernel

theorem step96663 : Forces 13 101 10 [3,1,0,7,0,8,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96664 : Forces 13 101 10 [3,1,9,7,0,8,6,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step161613 : Forces 13 101 11 [3,1,0,7,9,8,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161614 : Forces 13 101 11 [3,1,10,7,9,8,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step161615 : Forces 13 101 11 [3,1,0,7,9,8,6,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step161616 : Forces 13 101 11 [3,1,0,7,9,8,6,0,10,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step161617 : Forces 13 101 11 [3,1,0,7,9,8,6,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96665 : Forces 13 101 10 [3,1,0,7,9,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161615⟩, step161616⟩, True.intro⟩, step161617⟩, True.intro⟩
  decide +kernel

theorem step161618 : Forces 13 101 11 [3,1,0,7,0,8,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161619 : Forces 13 101 11 [3,1,10,7,0,8,6,9,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step161620 : Forces 13 101 11 [3,1,0,7,10,8,6,9,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step161621 : Forces 13 101 11 [3,1,0,7,0,8,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161622 : Forces 13 101 11 [3,1,0,7,0,8,6,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96666 : Forces 13 101 10 [3,1,0,7,0,8,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161619⟩, True.intro⟩, step161620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161621⟩, True.intro⟩, step161622⟩, True.intro⟩
  decide +kernel

theorem step96667 : Forces 13 101 10 [3,1,0,7,0,8,6,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96668 : Forces 13 101 10 [3,1,0,7,0,8,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47122 : Forces 13 101 9 [3,1,0,7,0,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96664⟩, True.intro⟩, step96665⟩, True.intro⟩, True.intro⟩, step96666⟩, step96667⟩, True.intro⟩, step96668⟩, True.intro⟩
  decide +kernel

theorem step96669 : Forces 13 101 10 [3,1,0,7,0,0,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96670 : Forces 13 101 10 [3,1,9,7,0,0,6,8,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step161623 : Forces 13 101 11 [3,1,0,7,9,0,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161624 : Forces 13 101 11 [3,1,10,7,9,0,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161625 : Forces 13 101 11 [3,1,0,7,9,10,6,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step161626 : Forces 13 101 11 [3,1,0,7,9,0,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step246684 : Forces 13 101 12 [3,1,0,7,9,0,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246685 : Forces 13 101 12 [3,1,11,7,9,0,6,8,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step246686 : Forces 13 101 12 [3,1,0,7,9,11,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step246687 : Forces 13 101 12 [3,1,0,7,9,0,6,8,11,5,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161627 : Forces 13 101 11 [3,1,0,7,9,0,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step246684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246685⟩, True.intro⟩, True.intro⟩, step246686⟩, True.intro⟩, True.intro⟩, step246687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96671 : Forces 13 101 10 [3,1,0,7,9,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161624⟩, True.intro⟩, True.intro⟩, step161625⟩, True.intro⟩, True.intro⟩, step161626⟩, True.intro⟩, step161627⟩, True.intro⟩
  decide +kernel

theorem step161628 : Forces 13 101 11 [3,1,0,7,0,9,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161629 : Forces 13 101 11 [3,1,10,7,0,9,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161630 : Forces 13 101 11 [3,1,0,7,10,9,6,8,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step161631 : Forces 13 101 11 [3,1,0,7,0,9,6,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161632 : Forces 13 101 11 [3,1,0,7,0,9,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96672 : Forces 13 101 10 [3,1,0,7,0,9,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161629⟩, True.intro⟩, step161630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161631⟩, True.intro⟩, step161632⟩, True.intro⟩
  decide +kernel

theorem step96673 : Forces 13 101 10 [3,1,0,7,0,0,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96674 : Forces 13 101 10 [3,1,0,7,0,0,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47123 : Forces 13 101 9 [3,1,0,7,0,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96670⟩, True.intro⟩, step96671⟩, step96672⟩, True.intro⟩, True.intro⟩, step96673⟩, True.intro⟩, step96674⟩, True.intro⟩
  decide +kernel

theorem step47124 : Forces 13 101 9 [3,1,0,7,0,0,6,0,8,5,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step96675 : Forces 13 101 10 [3,1,0,7,0,0,6,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step96676 : Forces 13 101 10 [3,1,9,7,0,0,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246688 : Forces 13 101 12 [3,1,0,7,9,0,6,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246689 : Forces 13 101 12 [3,1,11,7,9,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342831 : Forces 13 101 13 [3,1,0,7,9,11,6,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342832 : Forces 13 101 13 [3,1,12,7,9,11,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430912 : Forces 13 101 15 [3,1,0,7,9,11,6,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430913 : Forces 13 101 15 [3,1,14,7,9,11,6,12,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430914 : Forces 13 101 15 [3,1,0,7,9,11,6,12,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400864 : Forces 13 101 14 [3,1,0,7,9,11,6,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step430912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342833 : Forces 13 101 13 [3,1,0,7,9,11,6,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400864
  decide +kernel

theorem step342834 : Forces 13 101 13 [3,1,0,7,9,11,6,0,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246690 : Forces 13 101 12 [3,1,0,7,9,11,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step342831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342833⟩, step342834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342835 : Forces 13 101 13 [3,1,0,7,9,0,6,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342836 : Forces 13 101 13 [3,1,12,7,9,0,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430915 : Forces 13 101 15 [3,1,0,7,9,12,6,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430916 : Forces 13 101 15 [3,1,14,7,9,12,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430917 : Forces 13 101 15 [3,1,0,7,9,12,6,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400865 : Forces 13 101 14 [3,1,0,7,9,12,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step430915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342837 : Forces 13 101 13 [3,1,0,7,9,12,6,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400865
  decide +kernel

theorem step342838 : Forces 13 101 13 [3,1,0,7,9,0,6,11,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246691 : Forces 13 101 12 [3,1,0,7,9,0,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step342835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342836⟩, True.intro⟩, True.intro⟩, step342837⟩, True.intro⟩, True.intro⟩, step342838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246692 : Forces 13 101 12 [3,1,0,7,9,0,6,0,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161633 : Forces 13 101 11 [3,1,0,7,9,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step246688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246689⟩, True.intro⟩, True.intro⟩, step246690⟩, True.intro⟩, step246691⟩, step246692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96677 : Forces 13 101 10 [3,1,0,7,9,0,6,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161633
  decide +kernel

theorem step96678 : Forces 13 101 10 [3,1,0,7,0,9,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step96679 : Forces 13 101 10 [3,1,0,7,0,0,6,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step96680 : Forces 13 101 10 [3,1,0,7,0,0,6,0,9,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step47125 : Forces 13 101 9 [3,1,0,7,0,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96676⟩, True.intro⟩, step96677⟩, step96678⟩, True.intro⟩, step96679⟩, step96680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20533 : Forces 13 101 8 [3,1,0,7,0,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47120⟩, True.intro⟩, step47121⟩, step47122⟩, True.intro⟩, step47123⟩, step47124⟩, True.intro⟩, step47125⟩, True.intro⟩
  decide +kernel

theorem step47126 : Forces 13 101 9 [3,1,0,0,7,0,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47127 : Forces 13 101 9 [3,1,8,0,7,0,6,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step96681 : Forces 13 101 10 [3,1,0,8,7,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96682 : Forces 13 101 10 [3,1,9,8,7,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step96683 : Forces 13 101 10 [3,1,0,8,7,9,6,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96684 : Forces 13 101 10 [3,1,0,8,7,0,6,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96685 : Forces 13 101 10 [3,1,0,8,7,0,6,0,9,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d4316932520e4c831439882c518828c2),(541,p 0x3262d431692a520e44731439882c518820c2),(540,p 0x3262d431692a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step161634 : Forces 13 101 11 [3,1,0,8,7,0,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161635 : Forces 13 101 11 [3,1,10,8,7,0,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161636 : Forces 13 101 11 [3,1,0,8,7,10,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161637 : Forces 13 101 11 [3,1,0,8,7,0,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161638 : Forces 13 101 11 [3,1,0,8,7,0,6,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step96686 : Forces 13 101 10 [3,1,0,8,7,0,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161635⟩, True.intro⟩, True.intro⟩, step161636⟩, True.intro⟩, step161637⟩, step161638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47128 : Forces 13 101 9 [3,1,0,8,7,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96682⟩, True.intro⟩, True.intro⟩, step96683⟩, True.intro⟩, step96684⟩, step96685⟩, True.intro⟩, step96686⟩, True.intro⟩
  decide +kernel

theorem step96687 : Forces 13 101 10 [3,1,0,0,7,8,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96688 : Forces 13 101 10 [3,1,9,0,7,8,6,0,0,5,0,2] [] Required := by
  refine priced 10003 [(145,p 0x3262d4659290714830941478e41872083902),(346,p 0x3262d4659290714830941478c41862083102),(145,p 0x3262d4655250710830841478c41862083102),(1300,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step161639 : Forces 13 101 11 [3,1,0,9,7,8,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161640 : Forces 13 101 11 [3,1,10,9,7,8,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step161641 : Forces 13 101 11 [3,1,0,9,7,8,6,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step161642 : Forces 13 101 11 [3,1,0,9,7,8,6,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161643 : Forces 13 101 11 [3,1,0,9,7,8,6,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96689 : Forces 13 101 10 [3,1,0,9,7,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161641⟩, step161642⟩, True.intro⟩, step161643⟩, True.intro⟩
  decide +kernel

theorem step96690 : Forces 13 101 10 [3,1,0,0,7,8,6,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96691 : Forces 13 101 10 [3,1,0,0,7,8,6,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96692 : Forces 13 101 10 [3,1,0,0,7,8,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47129 : Forces 13 101 9 [3,1,0,0,7,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96688⟩, step96689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96690⟩, step96691⟩, True.intro⟩, step96692⟩, True.intro⟩
  decide +kernel

theorem step96693 : Forces 13 101 10 [3,1,0,0,7,0,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96694 : Forces 13 101 10 [3,1,9,0,7,0,6,8,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step161644 : Forces 13 101 11 [3,1,0,9,7,0,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161645 : Forces 13 101 11 [3,1,10,9,7,0,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161646 : Forces 13 101 11 [3,1,0,9,7,10,6,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step161647 : Forces 13 101 11 [3,1,0,9,7,0,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step246693 : Forces 13 101 12 [3,1,0,9,7,0,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246694 : Forces 13 101 12 [3,1,11,9,7,0,6,8,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step246695 : Forces 13 101 12 [3,1,0,9,7,11,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step246696 : Forces 13 101 12 [3,1,0,9,7,0,6,8,11,5,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161648 : Forces 13 101 11 [3,1,0,9,7,0,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step246693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246694⟩, True.intro⟩, True.intro⟩, step246695⟩, True.intro⟩, True.intro⟩, step246696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96695 : Forces 13 101 10 [3,1,0,9,7,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161645⟩, True.intro⟩, True.intro⟩, step161646⟩, True.intro⟩, True.intro⟩, step161647⟩, True.intro⟩, step161648⟩, True.intro⟩
  decide +kernel

theorem step96696 : Forces 13 101 10 [3,1,0,0,7,9,6,8,0,5,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step96697 : Forces 13 101 10 [3,1,0,0,7,0,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96698 : Forces 13 101 10 [3,1,0,0,7,0,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47130 : Forces 13 101 9 [3,1,0,0,7,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96694⟩, step96695⟩, True.intro⟩, step96696⟩, True.intro⟩, True.intro⟩, step96697⟩, True.intro⟩, step96698⟩, True.intro⟩
  decide +kernel

theorem step96699 : Forces 13 101 10 [3,1,0,0,7,0,6,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96700 : Forces 13 101 10 [3,1,9,0,7,0,6,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step96701 : Forces 13 101 10 [3,1,0,9,7,0,6,0,8,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d4316932520e4c831439882c518828c2),(541,p 0x3262d431692a520e44731439882c518820c2),(540,p 0x3262d431692a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step161649 : Forces 13 101 11 [3,1,0,0,7,9,6,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161650 : Forces 13 101 11 [3,1,10,0,7,9,6,0,8,5,0,2] [] Required := by
  refine priced 9999 [(645,p 0x19316a18b499290714830941478c41862083102),(1613,p 0xc96b5084202108)] ?_
  decide +kernel

theorem step161651 : Forces 13 101 11 [3,1,0,10,7,9,6,0,8,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c420c2c518828c2),(833,p 0x64c5a862d254a41c420c24418820c2),(417,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step161652 : Forces 13 101 11 [3,1,0,0,7,9,6,10,8,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step161653 : Forces 13 101 11 [3,1,0,0,7,9,6,0,8,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96702 : Forces 13 101 10 [3,1,0,0,7,9,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step161649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161650⟩, step161651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161652⟩, True.intro⟩, True.intro⟩, step161653⟩, True.intro⟩
  decide +kernel

theorem step96703 : Forces 13 101 10 [3,1,0,0,7,0,6,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96704 : Forces 13 101 10 [3,1,0,0,7,0,6,0,8,5,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step47131 : Forces 13 101 9 [3,1,0,0,7,0,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step96699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96700⟩, step96701⟩, True.intro⟩, step96702⟩, True.intro⟩, step96703⟩, True.intro⟩, True.intro⟩, step96704⟩, True.intro⟩
  decide +kernel

theorem step96705 : Forces 13 101 10 [3,1,0,0,7,0,6,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96706 : Forces 13 101 10 [3,1,9,0,7,0,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246697 : Forces 13 101 12 [3,1,0,9,7,0,6,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246698 : Forces 13 101 12 [3,1,11,9,7,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342839 : Forces 13 101 13 [3,1,0,9,7,11,6,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342840 : Forces 13 101 13 [3,1,12,9,7,11,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342841 : Forces 13 101 13 [3,1,0,9,7,11,6,12,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342842 : Forces 13 101 13 [3,1,0,9,7,11,6,0,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246699 : Forces 13 101 12 [3,1,0,9,7,11,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step342839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342841⟩, step342842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342843 : Forces 13 101 13 [3,1,0,9,7,0,6,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342844 : Forces 13 101 13 [3,1,12,9,7,0,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430918 : Forces 13 101 15 [3,1,0,9,7,12,6,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430919 : Forces 13 101 15 [3,1,14,9,7,12,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430920 : Forces 13 101 15 [3,1,0,9,7,12,6,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400866 : Forces 13 101 14 [3,1,0,9,7,12,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step430918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342845 : Forces 13 101 13 [3,1,0,9,7,12,6,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400866
  decide +kernel

theorem step342846 : Forces 13 101 13 [3,1,0,9,7,0,6,11,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246700 : Forces 13 101 12 [3,1,0,9,7,0,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step342843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342844⟩, True.intro⟩, True.intro⟩, step342845⟩, True.intro⟩, True.intro⟩, step342846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246701 : Forces 13 101 12 [3,1,0,9,7,0,6,0,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161654 : Forces 13 101 11 [3,1,0,9,7,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step246697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246698⟩, True.intro⟩, True.intro⟩, step246699⟩, True.intro⟩, step246700⟩, step246701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96707 : Forces 13 101 10 [3,1,0,9,7,0,6,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161654
  decide +kernel

theorem step96708 : Forces 13 101 10 [3,1,0,0,7,9,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step96709 : Forces 13 101 10 [3,1,0,0,7,0,6,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step96710 : Forces 13 101 10 [3,1,0,0,7,0,6,0,9,5,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47132 : Forces 13 101 9 [3,1,0,0,7,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96706⟩, step96707⟩, True.intro⟩, step96708⟩, True.intro⟩, step96709⟩, step96710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20534 : Forces 13 101 8 [3,1,0,0,7,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47127⟩, step47128⟩, True.intro⟩, step47129⟩, True.intro⟩, step47130⟩, step47131⟩, True.intro⟩, step47132⟩, True.intro⟩
  decide +kernel

theorem step47133 : Forces 13 101 9 [3,1,0,0,0,7,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step47134 : Forces 13 101 9 [3,1,8,0,0,7,6,0,0,5,0,2] [] Required := by
  refine priced 10001 [(266,p 0x64c5a8cae520e29062278c41862082902),(106,p 0x64c5a8caa4a0e21061e68841842082102),(266,p 0x64c5a8caa4a0e21061e58841842082102),(107,p 0x64c5a8ca64a0e21061e58841842082102),(957,p 0x3262d4553210710830f2c420c2104),(479,p 0xc96b51521081a2108)] ?_
  decide +kernel

theorem step96711 : Forces 13 101 10 [3,1,0,8,0,7,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step96712 : Forces 13 101 10 [3,1,9,8,0,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step161655 : Forces 13 101 11 [3,1,0,8,9,7,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161656 : Forces 13 101 11 [3,1,10,8,9,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step161657 : Forces 13 101 11 [3,1,0,8,9,7,6,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step161658 : Forces 13 101 11 [3,1,0,8,9,7,6,0,10,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step161659 : Forces 13 101 11 [3,1,0,8,9,7,6,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96713 : Forces 13 101 10 [3,1,0,8,9,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161657⟩, step161658⟩, True.intro⟩, step161659⟩, True.intro⟩
  decide +kernel

theorem step161660 : Forces 13 101 11 [3,1,0,8,0,7,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161661 : Forces 13 101 11 [3,1,10,8,0,7,6,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step161662 : Forces 13 101 11 [3,1,0,8,10,7,6,9,0,5,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step161663 : Forces 13 101 11 [3,1,0,8,0,7,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161664 : Forces 13 101 11 [3,1,0,8,0,7,6,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96714 : Forces 13 101 10 [3,1,0,8,0,7,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step161660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161661⟩, True.intro⟩, step161662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161663⟩, True.intro⟩, step161664⟩, True.intro⟩
  decide +kernel

theorem step96715 : Forces 13 101 10 [3,1,0,8,0,7,6,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step161665 : Forces 13 101 11 [3,1,0,8,0,7,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step161666 : Forces 13 101 11 [3,1,10,8,0,7,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342847 : Forces 13 101 13 [3,1,0,8,10,7,6,0,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step342848 : Forces 13 101 13 [3,1,12,8,10,7,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342849 : Forces 13 101 13 [3,1,0,8,10,7,6,12,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342850 : Forces 13 101 13 [3,1,0,8,10,7,6,0,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246702 : Forces 13 101 12 [3,1,0,8,10,7,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step342847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342849⟩, step342850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161667 : Forces 13 101 11 [3,1,0,8,10,7,6,0,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246702
  decide +kernel

theorem step161668 : Forces 13 101 11 [3,1,0,8,0,7,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161669 : Forces 13 101 11 [3,1,0,8,0,7,6,0,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step96716 : Forces 13 101 10 [3,1,0,8,0,7,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161666⟩, True.intro⟩, step161667⟩, True.intro⟩, True.intro⟩, step161668⟩, step161669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47135 : Forces 13 101 9 [3,1,0,8,0,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96712⟩, True.intro⟩, step96713⟩, True.intro⟩, True.intro⟩, step96714⟩, step96715⟩, True.intro⟩, step96716⟩, True.intro⟩
  decide +kernel

theorem step96717 : Forces 13 101 10 [3,1,0,0,8,7,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96718 : Forces 13 101 10 [3,1,9,0,8,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step161670 : Forces 13 101 11 [3,1,0,9,8,7,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161671 : Forces 13 101 11 [3,1,10,9,8,7,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step161672 : Forces 13 101 11 [3,1,0,9,8,7,6,10,0,5,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step161673 : Forces 13 101 11 [3,1,0,9,8,7,6,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161674 : Forces 13 101 11 [3,1,0,9,8,7,6,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96719 : Forces 13 101 10 [3,1,0,9,8,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161672⟩, step161673⟩, True.intro⟩, step161674⟩, True.intro⟩
  decide +kernel

theorem step96720 : Forces 13 101 10 [3,1,0,0,8,7,6,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step161675 : Forces 13 101 11 [3,1,0,0,8,7,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161676 : Forces 13 101 11 [3,1,10,0,8,7,6,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step161677 : Forces 13 101 11 [3,1,0,10,8,7,6,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step161678 : Forces 13 101 11 [3,1,0,0,8,7,6,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step161679 : Forces 13 101 11 [3,1,0,0,8,7,6,0,9,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96721 : Forces 13 101 10 [3,1,0,0,8,7,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step161675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161676⟩, step161677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161678⟩, True.intro⟩, True.intro⟩, step161679⟩, True.intro⟩
  decide +kernel

theorem step96722 : Forces 13 101 10 [3,1,0,0,8,7,6,0,0,5,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step47136 : Forces 13 101 9 [3,1,0,0,8,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96718⟩, step96719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96720⟩, step96721⟩, True.intro⟩, step96722⟩, True.intro⟩
  decide +kernel

theorem step96723 : Forces 13 101 10 [3,1,0,0,0,7,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96724 : Forces 13 101 10 [3,1,9,0,0,7,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step161680 : Forces 13 101 11 [3,1,0,9,0,7,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161681 : Forces 13 101 11 [3,1,10,9,0,7,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161682 : Forces 13 101 11 [3,1,0,9,10,7,6,8,0,5,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step161683 : Forces 13 101 11 [3,1,0,9,0,7,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step246703 : Forces 13 101 12 [3,1,0,9,0,7,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step246704 : Forces 13 101 12 [3,1,11,9,0,7,6,8,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step449072 : Forces 13 101 17 [3,1,0,9,11,7,6,8,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449073 : Forces 13 101 17 [3,1,16,9,11,7,6,8,0,5,10,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449074 : Forces 13 101 17 [3,1,0,9,11,7,6,8,16,5,10,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step443944 : Forces 13 101 16 [3,1,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step449072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430921 : Forces 13 101 15 [3,1,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step443944
  decide +kernel

theorem step400867 : Forces 13 101 14 [3,1,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step430921
  decide +kernel

theorem step342851 : Forces 13 101 13 [3,1,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 5 7 ?_ step400867
  decide +kernel

theorem step246705 : Forces 13 101 12 [3,1,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step342851
  decide +kernel

theorem step246706 : Forces 13 101 12 [3,1,0,9,0,7,6,8,11,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step161684 : Forces 13 101 11 [3,1,0,9,0,7,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step246703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246704⟩, True.intro⟩, step246705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96725 : Forces 13 101 10 [3,1,0,9,0,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step161680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161681⟩, True.intro⟩, step161682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161683⟩, True.intro⟩, step161684⟩, True.intro⟩
  decide +kernel

theorem step96726 : Forces 13 101 10 [3,1,0,0,9,7,6,8,0,5,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step96727 : Forces 13 101 10 [3,1,0,0,0,7,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96728 : Forces 13 101 10 [3,1,0,0,0,7,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47137 : Forces 13 101 9 [3,1,0,0,0,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96724⟩, step96725⟩, step96726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96727⟩, True.intro⟩, step96728⟩, True.intro⟩
  decide +kernel

theorem step47138 : Forces 13 101 9 [3,1,0,0,0,7,6,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step47139 : Forces 13 101 9 [3,1,0,0,0,7,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20535 : Forces 13 101 8 [3,1,0,0,0,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47134⟩, step47135⟩, step47136⟩, True.intro⟩, True.intro⟩, step47137⟩, step47138⟩, True.intro⟩, step47139⟩, True.intro⟩
  decide +kernel

end Pure13L101
