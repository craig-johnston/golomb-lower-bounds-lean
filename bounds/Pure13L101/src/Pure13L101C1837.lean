import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45480 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45481 : Forces 13 101 9 [2,1,8,7,0,0,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156979 : Forces 13 101 11 [2,1,0,7,8,0,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step156980 : Forces 13 101 11 [2,1,10,7,8,0,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step239149 : Forces 13 101 12 [2,1,0,7,8,10,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239150 : Forces 13 101 12 [2,1,11,7,8,10,6,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step334545 : Forces 13 101 13 [2,1,0,7,8,10,6,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334546 : Forces 13 101 13 [2,1,12,7,8,10,6,11,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step396643 : Forces 13 101 14 [2,1,0,7,8,10,6,11,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396644 : Forces 13 101 14 [2,1,13,7,8,10,6,11,12,0,5,4] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step396645 : Forces 13 101 14 [2,1,0,7,8,10,6,11,12,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step334547 : Forces 13 101 13 [2,1,0,7,8,10,6,11,12,0,5,4] [] Required := by
  refine splitGap ?_ step396643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334548 : Forces 13 101 13 [2,1,0,7,8,10,6,11,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239151 : Forces 13 101 12 [2,1,0,7,8,10,6,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step334545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334547⟩, step334548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334549 : Forces 13 101 13 [2,1,0,7,8,10,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334550 : Forces 13 101 13 [2,1,12,7,8,10,6,0,11,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step334551 : Forces 13 101 13 [2,1,0,7,8,10,6,12,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step396646 : Forces 13 101 14 [2,1,0,7,8,10,6,0,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396647 : Forces 13 101 14 [2,1,13,7,8,10,6,0,11,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396648 : Forces 13 101 14 [2,1,0,7,8,10,6,13,11,12,5,4] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step334552 : Forces 13 101 13 [2,1,0,7,8,10,6,0,11,12,5,4] [] Required := by
  refine splitGap ?_ step396646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239152 : Forces 13 101 12 [2,1,0,7,8,10,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334551⟩, True.intro⟩, step334552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239153 : Forces 13 101 12 [2,1,0,7,8,10,6,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156981 : Forces 13 101 11 [2,1,0,7,8,10,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239151⟩, step239152⟩, step239153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239154 : Forces 13 101 12 [2,1,0,7,8,0,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239155 : Forces 13 101 12 [2,1,11,7,8,0,6,10,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step334553 : Forces 13 101 13 [2,1,0,7,8,11,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334554 : Forces 13 101 13 [2,1,12,7,8,11,6,10,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step396649 : Forces 13 101 14 [2,1,0,7,8,11,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396650 : Forces 13 101 14 [2,1,13,7,8,11,6,10,12,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step396651 : Forces 13 101 14 [2,1,0,7,8,11,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334555 : Forces 13 101 13 [2,1,0,7,8,11,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step396649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334556 : Forces 13 101 13 [2,1,0,7,8,11,6,10,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239156 : Forces 13 101 12 [2,1,0,7,8,11,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334555⟩, step334556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334557 : Forces 13 101 13 [2,1,0,7,8,0,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334558 : Forces 13 101 13 [2,1,12,7,8,0,6,10,11,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step334559 : Forces 13 101 13 [2,1,0,7,8,12,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334560 : Forces 13 101 13 [2,1,0,7,8,0,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239157 : Forces 13 101 12 [2,1,0,7,8,0,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334558⟩, True.intro⟩, True.intro⟩, step334559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239158 : Forces 13 101 12 [2,1,0,7,8,0,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step156982 : Forces 13 101 11 [2,1,0,7,8,0,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239155⟩, True.intro⟩, True.intro⟩, step239156⟩, True.intro⟩, True.intro⟩, step239157⟩, step239158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239159 : Forces 13 101 12 [2,1,0,7,8,0,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239160 : Forces 13 101 12 [2,1,11,7,8,0,6,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step334561 : Forces 13 101 13 [2,1,0,7,8,11,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334562 : Forces 13 101 13 [2,1,12,7,8,11,6,0,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step396652 : Forces 13 101 14 [2,1,0,7,8,11,6,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396653 : Forces 13 101 14 [2,1,13,7,8,11,6,12,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step396654 : Forces 13 101 14 [2,1,0,7,8,11,6,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334563 : Forces 13 101 13 [2,1,0,7,8,11,6,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step396652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334564 : Forces 13 101 13 [2,1,0,7,8,11,6,0,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239161 : Forces 13 101 12 [2,1,0,7,8,11,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334563⟩, True.intro⟩, step334564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334565 : Forces 13 101 13 [2,1,0,7,8,0,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334566 : Forces 13 101 13 [2,1,12,7,8,0,6,11,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step334567 : Forces 13 101 13 [2,1,0,7,8,12,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334568 : Forces 13 101 13 [2,1,0,7,8,0,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239162 : Forces 13 101 12 [2,1,0,7,8,0,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334566⟩, True.intro⟩, True.intro⟩, step334567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334569 : Forces 13 101 13 [2,1,0,7,8,0,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step334570 : Forces 13 101 13 [2,1,12,7,8,0,6,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334571 : Forces 13 101 13 [2,1,0,7,8,12,6,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step396655 : Forces 13 101 14 [2,1,0,7,8,0,6,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396656 : Forces 13 101 14 [2,1,13,7,8,0,6,12,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396657 : Forces 13 101 14 [2,1,0,7,8,13,6,12,10,11,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step334572 : Forces 13 101 13 [2,1,0,7,8,0,6,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step396655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396656⟩, True.intro⟩, True.intro⟩, step396657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239163 : Forces 13 101 12 [2,1,0,7,8,0,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334570⟩, True.intro⟩, True.intro⟩, step334571⟩, True.intro⟩, step334572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156983 : Forces 13 101 11 [2,1,0,7,8,0,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239160⟩, True.intro⟩, True.intro⟩, step239161⟩, True.intro⟩, step239162⟩, True.intro⟩, step239163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156984 : Forces 13 101 11 [2,1,0,7,8,0,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93679 : Forces 13 101 10 [2,1,0,7,8,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156980⟩, True.intro⟩, True.intro⟩, step156981⟩, True.intro⟩, step156982⟩, step156983⟩, step156984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45482 : Forces 13 101 9 [2,1,0,7,8,0,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93679
  decide +kernel

theorem step156985 : Forces 13 101 11 [2,1,0,7,0,8,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156986 : Forces 13 101 11 [2,1,10,7,0,8,6,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step239164 : Forces 13 101 12 [2,1,0,7,10,8,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239165 : Forces 13 101 12 [2,1,11,7,10,8,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step239166 : Forces 13 101 12 [2,1,0,7,10,8,6,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step334573 : Forces 13 101 13 [2,1,0,7,10,8,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334574 : Forces 13 101 13 [2,1,12,7,10,8,6,0,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step334575 : Forces 13 101 13 [2,1,0,7,10,8,6,12,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334576 : Forces 13 101 13 [2,1,0,7,10,8,6,0,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239167 : Forces 13 101 12 [2,1,0,7,10,8,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334575⟩, True.intro⟩, step334576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334577 : Forces 13 101 13 [2,1,0,7,10,8,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334578 : Forces 13 101 13 [2,1,12,7,10,8,6,0,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334579 : Forces 13 101 13 [2,1,0,7,10,8,6,12,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step396658 : Forces 13 101 14 [2,1,0,7,10,8,6,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396659 : Forces 13 101 14 [2,1,13,7,10,8,6,0,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396660 : Forces 13 101 14 [2,1,0,7,10,8,6,13,12,11,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step334580 : Forces 13 101 13 [2,1,0,7,10,8,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step396658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239168 : Forces 13 101 12 [2,1,0,7,10,8,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step334577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334579⟩, step334580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156987 : Forces 13 101 11 [2,1,0,7,10,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239166⟩, step239167⟩, step239168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239169 : Forces 13 101 12 [2,1,0,7,0,8,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239170 : Forces 13 101 12 [2,1,11,7,0,8,6,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334581 : Forces 13 101 13 [2,1,0,7,11,8,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334582 : Forces 13 101 13 [2,1,12,7,11,8,6,10,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step396661 : Forces 13 101 14 [2,1,0,7,11,8,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396662 : Forces 13 101 14 [2,1,13,7,11,8,6,10,12,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396663 : Forces 13 101 14 [2,1,0,7,11,8,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334583 : Forces 13 101 13 [2,1,0,7,11,8,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step396661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396664 : Forces 13 101 14 [2,1,0,7,11,8,6,10,0,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396665 : Forces 13 101 14 [2,1,13,7,11,8,6,10,0,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396666 : Forces 13 101 14 [2,1,0,7,11,8,6,10,13,12,5,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step334584 : Forces 13 101 13 [2,1,0,7,11,8,6,10,0,12,5,4] [] Required := by
  refine splitGap ?_ step396664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239171 : Forces 13 101 12 [2,1,0,7,11,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334583⟩, step334584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334585 : Forces 13 101 13 [2,1,0,7,0,8,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334586 : Forces 13 101 13 [2,1,12,7,0,8,6,10,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step334587 : Forces 13 101 13 [2,1,0,7,12,8,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334588 : Forces 13 101 13 [2,1,0,7,0,8,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239172 : Forces 13 101 12 [2,1,0,7,0,8,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334586⟩, True.intro⟩, step334587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239173 : Forces 13 101 12 [2,1,0,7,0,8,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step156988 : Forces 13 101 11 [2,1,0,7,0,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239170⟩, True.intro⟩, step239171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239172⟩, step239173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239174 : Forces 13 101 12 [2,1,0,7,0,8,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239175 : Forces 13 101 12 [2,1,11,7,0,8,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334589 : Forces 13 101 13 [2,1,0,7,11,8,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334590 : Forces 13 101 13 [2,1,12,7,11,8,6,0,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step334591 : Forces 13 101 13 [2,1,0,7,11,8,6,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step396667 : Forces 13 101 14 [2,1,0,7,11,8,6,0,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396668 : Forces 13 101 14 [2,1,13,7,11,8,6,0,10,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396669 : Forces 13 101 14 [2,1,0,7,11,8,6,13,10,12,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step334592 : Forces 13 101 13 [2,1,0,7,11,8,6,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step396667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239176 : Forces 13 101 12 [2,1,0,7,11,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334591⟩, True.intro⟩, step334592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334593 : Forces 13 101 13 [2,1,0,7,0,8,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334594 : Forces 13 101 13 [2,1,12,7,0,8,6,11,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step334595 : Forces 13 101 13 [2,1,0,7,12,8,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334596 : Forces 13 101 13 [2,1,0,7,0,8,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239177 : Forces 13 101 12 [2,1,0,7,0,8,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334594⟩, True.intro⟩, step334595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334597 : Forces 13 101 13 [2,1,0,7,0,8,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334598 : Forces 13 101 13 [2,1,12,7,0,8,6,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334599 : Forces 13 101 13 [2,1,0,7,12,8,6,0,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step334600 : Forces 13 101 13 [2,1,0,7,0,8,6,12,10,11,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step239178 : Forces 13 101 12 [2,1,0,7,0,8,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334598⟩, True.intro⟩, step334599⟩, True.intro⟩, True.intro⟩, step334600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156989 : Forces 13 101 11 [2,1,0,7,0,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239175⟩, True.intro⟩, step239176⟩, True.intro⟩, True.intro⟩, step239177⟩, True.intro⟩, step239178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239179 : Forces 13 101 12 [2,1,0,7,0,8,6,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step239180 : Forces 13 101 12 [2,1,11,7,0,8,6,0,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step239181 : Forces 13 101 12 [2,1,0,7,11,8,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step334601 : Forces 13 101 13 [2,1,0,7,0,8,6,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334602 : Forces 13 101 13 [2,1,12,7,0,8,6,11,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334603 : Forces 13 101 13 [2,1,0,7,12,8,6,11,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step396670 : Forces 13 101 14 [2,1,0,7,0,8,6,11,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396671 : Forces 13 101 14 [2,1,13,7,0,8,6,11,12,10,5,4] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step396672 : Forces 13 101 14 [2,1,0,7,13,8,6,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step334604 : Forces 13 101 13 [2,1,0,7,0,8,6,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step396670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396671⟩, True.intro⟩, step396672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239182 : Forces 13 101 12 [2,1,0,7,0,8,6,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step334601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334602⟩, True.intro⟩, step334603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334605 : Forces 13 101 13 [2,1,0,7,0,8,6,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334606 : Forces 13 101 13 [2,1,12,7,0,8,6,0,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334607 : Forces 13 101 13 [2,1,0,7,12,8,6,0,11,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334608 : Forces 13 101 13 [2,1,0,7,0,8,6,12,11,10,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step239183 : Forces 13 101 12 [2,1,0,7,0,8,6,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step334605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334606⟩, True.intro⟩, step334607⟩, True.intro⟩, True.intro⟩, step334608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156990 : Forces 13 101 11 [2,1,0,7,0,8,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step239179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239180⟩, True.intro⟩, step239181⟩, True.intro⟩, True.intro⟩, step239182⟩, step239183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93680 : Forces 13 101 10 [2,1,0,7,0,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156986⟩, True.intro⟩, step156987⟩, True.intro⟩, True.intro⟩, step156988⟩, step156989⟩, step156990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45483 : Forces 13 101 9 [2,1,0,7,0,8,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93680
  decide +kernel

theorem step156991 : Forces 13 101 11 [2,1,0,7,0,0,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step156992 : Forces 13 101 11 [2,1,10,7,0,0,6,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step239184 : Forces 13 101 12 [2,1,0,7,10,0,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239185 : Forces 13 101 12 [2,1,11,7,10,0,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239186 : Forces 13 101 12 [2,1,0,7,10,11,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step334609 : Forces 13 101 13 [2,1,0,7,10,0,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334610 : Forces 13 101 13 [2,1,12,7,10,0,6,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step396673 : Forces 13 101 14 [2,1,0,7,10,12,6,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396674 : Forces 13 101 14 [2,1,13,7,10,12,6,8,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396675 : Forces 13 101 14 [2,1,0,7,10,12,6,8,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step334611 : Forces 13 101 13 [2,1,0,7,10,12,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step396673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334612 : Forces 13 101 13 [2,1,0,7,10,0,6,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239187 : Forces 13 101 12 [2,1,0,7,10,0,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334610⟩, True.intro⟩, True.intro⟩, step334611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334613 : Forces 13 101 13 [2,1,0,7,10,0,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334614 : Forces 13 101 13 [2,1,12,7,10,0,6,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396676 : Forces 13 101 14 [2,1,0,7,10,12,6,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396677 : Forces 13 101 14 [2,1,13,7,10,12,6,8,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396678 : Forces 13 101 14 [2,1,0,7,10,12,6,8,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step334615 : Forces 13 101 13 [2,1,0,7,10,12,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step396676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334616 : Forces 13 101 13 [2,1,0,7,10,0,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239188 : Forces 13 101 12 [2,1,0,7,10,0,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step334613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334614⟩, True.intro⟩, True.intro⟩, step334615⟩, True.intro⟩, True.intro⟩, step334616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156993 : Forces 13 101 11 [2,1,0,7,10,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239185⟩, True.intro⟩, True.intro⟩, step239186⟩, True.intro⟩, True.intro⟩, step239187⟩, step239188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239189 : Forces 13 101 12 [2,1,0,7,0,10,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239190 : Forces 13 101 12 [2,1,11,7,0,10,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334617 : Forces 13 101 13 [2,1,0,7,11,10,6,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334618 : Forces 13 101 13 [2,1,12,7,11,10,6,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step396679 : Forces 13 101 14 [2,1,0,7,11,10,6,8,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396680 : Forces 13 101 14 [2,1,13,7,11,10,6,8,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step396681 : Forces 13 101 14 [2,1,0,7,11,10,6,8,12,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step334619 : Forces 13 101 13 [2,1,0,7,11,10,6,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step396679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334620 : Forces 13 101 13 [2,1,0,7,11,10,6,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239191 : Forces 13 101 12 [2,1,0,7,11,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step334617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334619⟩, step334620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334621 : Forces 13 101 13 [2,1,0,7,0,10,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334622 : Forces 13 101 13 [2,1,12,7,0,10,6,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step334623 : Forces 13 101 13 [2,1,0,7,12,10,6,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step396682 : Forces 13 101 14 [2,1,0,7,0,10,6,8,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396683 : Forces 13 101 14 [2,1,13,7,0,10,6,8,11,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396684 : Forces 13 101 14 [2,1,0,7,13,10,6,8,11,12,5,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step334624 : Forces 13 101 13 [2,1,0,7,0,10,6,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step396682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396683⟩, True.intro⟩, step396684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239192 : Forces 13 101 12 [2,1,0,7,0,10,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334622⟩, True.intro⟩, step334623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239193 : Forces 13 101 12 [2,1,0,7,0,10,6,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156994 : Forces 13 101 11 [2,1,0,7,0,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239190⟩, True.intro⟩, step239191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239192⟩, step239193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239194 : Forces 13 101 12 [2,1,0,7,0,0,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239195 : Forces 13 101 12 [2,1,11,7,0,0,6,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step239196 : Forces 13 101 12 [2,1,0,7,11,0,6,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334625 : Forces 13 101 13 [2,1,0,7,0,11,6,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334626 : Forces 13 101 13 [2,1,12,7,0,11,6,8,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step396685 : Forces 13 101 14 [2,1,0,7,12,11,6,8,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396686 : Forces 13 101 14 [2,1,13,7,12,11,6,8,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396687 : Forces 13 101 14 [2,1,0,7,12,11,6,8,10,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step334627 : Forces 13 101 13 [2,1,0,7,12,11,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step396685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334628 : Forces 13 101 13 [2,1,0,7,0,11,6,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239197 : Forces 13 101 12 [2,1,0,7,0,11,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334626⟩, True.intro⟩, step334627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239198 : Forces 13 101 12 [2,1,0,7,0,0,6,8,10,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step156995 : Forces 13 101 11 [2,1,0,7,0,0,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step239194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239195⟩, True.intro⟩, step239196⟩, step239197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239199 : Forces 13 101 12 [2,1,0,7,0,0,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239200 : Forces 13 101 12 [2,1,11,7,0,0,6,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step334629 : Forces 13 101 13 [2,1,0,7,11,0,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334630 : Forces 13 101 13 [2,1,12,7,11,0,6,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334631 : Forces 13 101 13 [2,1,0,7,11,12,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step334632 : Forces 13 101 13 [2,1,0,7,11,0,6,8,12,10,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239201 : Forces 13 101 12 [2,1,0,7,11,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334630⟩, True.intro⟩, True.intro⟩, step334631⟩, True.intro⟩, True.intro⟩, step334632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334633 : Forces 13 101 13 [2,1,0,7,0,11,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334634 : Forces 13 101 13 [2,1,12,7,0,11,6,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334635 : Forces 13 101 13 [2,1,0,7,12,11,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334636 : Forces 13 101 13 [2,1,0,7,0,11,6,8,12,10,5,4] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step239202 : Forces 13 101 12 [2,1,0,7,0,11,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334634⟩, True.intro⟩, step334635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239203 : Forces 13 101 12 [2,1,0,7,0,0,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156996 : Forces 13 101 11 [2,1,0,7,0,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step239199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239200⟩, True.intro⟩, step239201⟩, step239202⟩, True.intro⟩, True.intro⟩, step239203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93681 : Forces 13 101 10 [2,1,0,7,0,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156992⟩, True.intro⟩, step156993⟩, step156994⟩, True.intro⟩, True.intro⟩, step156995⟩, step156996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45484 : Forces 13 101 9 [2,1,0,7,0,0,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93681
  decide +kernel

theorem step156997 : Forces 13 101 11 [2,1,0,7,0,0,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step156998 : Forces 13 101 11 [2,1,10,7,0,0,6,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step239204 : Forces 13 101 12 [2,1,0,7,10,0,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239205 : Forces 13 101 12 [2,1,11,7,10,0,6,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step239206 : Forces 13 101 12 [2,1,0,7,10,11,6,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step239207 : Forces 13 101 12 [2,1,0,7,10,0,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step334637 : Forces 13 101 13 [2,1,0,7,10,0,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step334638 : Forces 13 101 13 [2,1,12,7,10,0,6,0,8,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334639 : Forces 13 101 13 [2,1,0,7,10,12,6,0,8,11,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step334640 : Forces 13 101 13 [2,1,0,7,10,0,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239208 : Forces 13 101 12 [2,1,0,7,10,0,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334638⟩, True.intro⟩, True.intro⟩, step334639⟩, True.intro⟩, step334640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156999 : Forces 13 101 11 [2,1,0,7,10,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239205⟩, True.intro⟩, True.intro⟩, step239206⟩, True.intro⟩, step239207⟩, True.intro⟩, step239208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239209 : Forces 13 101 12 [2,1,0,7,0,10,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239210 : Forces 13 101 12 [2,1,11,7,0,10,6,0,8,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334641 : Forces 13 101 13 [2,1,0,7,11,10,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334642 : Forces 13 101 13 [2,1,12,7,11,10,6,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step334643 : Forces 13 101 13 [2,1,0,7,11,10,6,12,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334644 : Forces 13 101 13 [2,1,0,7,11,10,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239211 : Forces 13 101 12 [2,1,0,7,11,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334643⟩, True.intro⟩, step334644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334645 : Forces 13 101 13 [2,1,0,7,0,10,6,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334646 : Forces 13 101 13 [2,1,12,7,0,10,6,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step334647 : Forces 13 101 13 [2,1,0,7,12,10,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334648 : Forces 13 101 13 [2,1,0,7,0,10,6,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239212 : Forces 13 101 12 [2,1,0,7,0,10,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334646⟩, True.intro⟩, step334647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239213 : Forces 13 101 12 [2,1,0,7,0,10,6,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157000 : Forces 13 101 11 [2,1,0,7,0,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239210⟩, True.intro⟩, step239211⟩, True.intro⟩, True.intro⟩, step239212⟩, True.intro⟩, step239213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239214 : Forces 13 101 12 [2,1,0,7,0,0,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239215 : Forces 13 101 12 [2,1,11,7,0,0,6,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step239216 : Forces 13 101 12 [2,1,0,7,11,0,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334649 : Forces 13 101 13 [2,1,0,7,0,11,6,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334650 : Forces 13 101 13 [2,1,12,7,0,11,6,10,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step396688 : Forces 13 101 14 [2,1,0,7,12,11,6,10,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396689 : Forces 13 101 14 [2,1,13,7,12,11,6,10,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396690 : Forces 13 101 14 [2,1,0,7,12,11,6,10,8,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step334651 : Forces 13 101 13 [2,1,0,7,12,11,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step396688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334652 : Forces 13 101 13 [2,1,0,7,0,11,6,10,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239217 : Forces 13 101 12 [2,1,0,7,0,11,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step334649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334650⟩, True.intro⟩, step334651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239218 : Forces 13 101 12 [2,1,0,7,0,0,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157001 : Forces 13 101 11 [2,1,0,7,0,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step239214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239215⟩, True.intro⟩, step239216⟩, step239217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239219 : Forces 13 101 12 [2,1,0,7,0,0,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step239220 : Forces 13 101 12 [2,1,11,7,0,0,6,0,8,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step239221 : Forces 13 101 12 [2,1,0,7,11,0,6,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239222 : Forces 13 101 12 [2,1,0,7,0,11,6,0,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step239223 : Forces 13 101 12 [2,1,0,7,0,0,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step157002 : Forces 13 101 11 [2,1,0,7,0,0,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step239219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239220⟩, True.intro⟩, step239221⟩, step239222⟩, True.intro⟩, step239223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93682 : Forces 13 101 10 [2,1,0,7,0,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156998⟩, True.intro⟩, step156999⟩, step157000⟩, True.intro⟩, step157001⟩, True.intro⟩, step157002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45485 : Forces 13 101 9 [2,1,0,7,0,0,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93682
  decide +kernel

theorem step157003 : Forces 13 101 11 [2,1,0,7,0,0,6,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157004 : Forces 13 101 11 [2,1,10,7,0,0,6,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step157005 : Forces 13 101 11 [2,1,0,7,10,0,6,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step239224 : Forces 13 101 12 [2,1,0,7,0,10,6,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step239225 : Forces 13 101 12 [2,1,11,7,0,10,6,0,0,8,5,4] [] Required := by
  refine priced 2 [(2,p 0x264210)] ?_
  decide +kernel

theorem step334653 : Forces 13 101 13 [2,1,0,7,11,10,6,0,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334654 : Forces 13 101 13 [2,1,12,7,11,10,6,0,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334655 : Forces 13 101 13 [2,1,0,7,11,10,6,12,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step429331 : Forces 13 101 15 [2,1,0,7,11,10,6,0,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429332 : Forces 13 101 15 [2,1,14,7,11,10,6,0,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429333 : Forces 13 101 15 [2,1,0,7,11,10,6,14,12,8,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step396691 : Forces 13 101 14 [2,1,0,7,11,10,6,0,12,8,5,4] [] Required := by
  refine splitGap ?_ step429331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334656 : Forces 13 101 13 [2,1,0,7,11,10,6,0,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396691
  decide +kernel

theorem step239226 : Forces 13 101 12 [2,1,0,7,11,10,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step334653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334655⟩, step334656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239227 : Forces 13 101 12 [2,1,0,7,0,10,6,11,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step334657 : Forces 13 101 13 [2,1,0,7,0,10,6,0,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334658 : Forces 13 101 13 [2,1,12,7,0,10,6,0,11,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334659 : Forces 13 101 13 [2,1,0,7,12,10,6,0,11,8,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step334660 : Forces 13 101 13 [2,1,0,7,0,10,6,12,11,8,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step239228 : Forces 13 101 12 [2,1,0,7,0,10,6,0,11,8,5,4] [] Required := by
  refine splitGap ?_ step334657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334658⟩, True.intro⟩, step334659⟩, True.intro⟩, True.intro⟩, step334660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157006 : Forces 13 101 11 [2,1,0,7,0,10,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step239224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239225⟩, True.intro⟩, step239226⟩, True.intro⟩, True.intro⟩, step239227⟩, step239228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239229 : Forces 13 101 12 [2,1,0,7,0,0,6,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239230 : Forces 13 101 12 [2,1,11,7,0,0,6,10,0,8,5,4] [] Required := by
  refine priced 9 [(1,p 0xc94940949c89e3148),(1,p 0xa4a47962948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step334661 : Forces 13 101 13 [2,1,0,7,11,0,6,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334662 : Forces 13 101 13 [2,1,12,7,11,0,6,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334663 : Forces 13 101 13 [2,1,0,7,11,12,6,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step334664 : Forces 13 101 13 [2,1,0,7,11,0,6,10,12,8,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239231 : Forces 13 101 12 [2,1,0,7,11,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step334661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334662⟩, True.intro⟩, True.intro⟩, step334663⟩, True.intro⟩, True.intro⟩, step334664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239232 : Forces 13 101 12 [2,1,0,7,0,11,6,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239233 : Forces 13 101 12 [2,1,0,7,0,0,6,10,11,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157007 : Forces 13 101 11 [2,1,0,7,0,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step239229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239230⟩, True.intro⟩, step239231⟩, step239232⟩, True.intro⟩, True.intro⟩, step239233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239234 : Forces 13 101 12 [2,1,0,7,0,0,6,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step239235 : Forces 13 101 12 [2,1,11,7,0,0,6,0,10,8,5,4] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step239236 : Forces 13 101 12 [2,1,0,7,11,0,6,0,10,8,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239237 : Forces 13 101 12 [2,1,0,7,0,11,6,0,10,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239238 : Forces 13 101 12 [2,1,0,7,0,0,6,11,10,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step157008 : Forces 13 101 11 [2,1,0,7,0,0,6,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step239234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239235⟩, True.intro⟩, step239236⟩, step239237⟩, True.intro⟩, step239238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93683 : Forces 13 101 10 [2,1,0,7,0,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step157003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157004⟩, True.intro⟩, step157005⟩, step157006⟩, True.intro⟩, step157007⟩, step157008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45486 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93683
  decide +kernel

theorem step20058 : Forces 13 101 8 [2,1,0,7,0,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45481⟩, True.intro⟩, step45482⟩, step45483⟩, True.intro⟩, step45484⟩, step45485⟩, step45486⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
