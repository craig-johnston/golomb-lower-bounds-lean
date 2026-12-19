import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23180 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23181 : Forces 13 101 9 [1,2,8,5,0,0,7,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51756 : Forces 13 101 10 [1,2,0,5,8,0,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step51757 : Forces 13 101 10 [1,2,9,5,8,0,7,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step51758 : Forces 13 101 10 [1,2,0,5,8,9,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step168680 : Forces 13 101 12 [1,2,0,5,8,0,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168681 : Forces 13 101 12 [1,2,11,5,8,0,7,9,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168682 : Forces 13 101 12 [1,2,0,5,8,11,7,9,0,0,6,4] [] Required := by
  refine priced 10000 [(741,p 0x32c96940a49c4a4c2c518828c2),(370,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step168683 : Forces 13 101 12 [1,2,0,5,8,0,7,9,11,0,6,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step256112 : Forces 13 101 13 [1,2,0,5,8,0,7,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256113 : Forces 13 101 13 [1,2,12,5,8,0,7,9,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step404515 : Forces 13 101 15 [1,2,0,5,8,12,7,9,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404516 : Forces 13 101 15 [1,2,14,5,8,12,7,9,0,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step404517 : Forces 13 101 15 [1,2,0,5,8,12,7,9,14,11,6,4] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step350279 : Forces 13 101 14 [1,2,0,5,8,12,7,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step404515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256114 : Forces 13 101 13 [1,2,0,5,8,12,7,9,0,11,6,4] [] Required := by
  refine advance 3 5 ?_ step350279
  decide +kernel

theorem step256115 : Forces 13 101 13 [1,2,0,5,8,0,7,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168684 : Forces 13 101 12 [1,2,0,5,8,0,7,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step256112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256113⟩, True.intro⟩, True.intro⟩, step256114⟩, True.intro⟩, True.intro⟩, step256115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102798 : Forces 13 101 11 [1,2,0,5,8,0,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step168680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168681⟩, True.intro⟩, True.intro⟩, step168682⟩, True.intro⟩, True.intro⟩, step168683⟩, step168684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51759 : Forces 13 101 10 [1,2,0,5,8,0,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102798
  decide +kernel

theorem step168685 : Forces 13 101 12 [1,2,0,5,8,0,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168686 : Forces 13 101 12 [1,2,11,5,8,0,7,0,9,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step256116 : Forces 13 101 13 [1,2,0,5,8,11,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256117 : Forces 13 101 13 [1,2,12,5,8,11,7,0,9,0,6,4] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step256118 : Forces 13 101 13 [1,2,0,5,8,11,7,12,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step256119 : Forces 13 101 13 [1,2,0,5,8,11,7,0,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168687 : Forces 13 101 12 [1,2,0,5,8,11,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256118⟩, True.intro⟩, step256119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168688 : Forces 13 101 12 [1,2,0,5,8,0,7,11,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256120 : Forces 13 101 13 [1,2,0,5,8,0,7,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256121 : Forces 13 101 13 [1,2,12,5,8,0,7,0,9,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256122 : Forces 13 101 13 [1,2,0,5,8,12,7,0,9,11,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step256123 : Forces 13 101 13 [1,2,0,5,8,0,7,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168689 : Forces 13 101 12 [1,2,0,5,8,0,7,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step256120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256121⟩, True.intro⟩, True.intro⟩, step256122⟩, True.intro⟩, step256123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102799 : Forces 13 101 11 [1,2,0,5,8,0,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step168685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168686⟩, True.intro⟩, True.intro⟩, step168687⟩, True.intro⟩, step168688⟩, True.intro⟩, step168689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51760 : Forces 13 101 10 [1,2,0,5,8,0,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102799
  decide +kernel

theorem step168690 : Forces 13 101 12 [1,2,0,5,8,0,7,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168691 : Forces 13 101 12 [1,2,11,5,8,0,7,0,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step168692 : Forces 13 101 12 [1,2,0,5,8,11,7,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step256124 : Forces 13 101 13 [1,2,0,5,8,0,7,11,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256125 : Forces 13 101 13 [1,2,12,5,8,0,7,11,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256126 : Forces 13 101 13 [1,2,0,5,8,12,7,11,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step404518 : Forces 13 101 15 [1,2,0,5,8,0,7,11,12,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404519 : Forces 13 101 15 [1,2,14,5,8,0,7,11,12,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404520 : Forces 13 101 15 [1,2,0,5,8,14,7,11,12,9,6,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step350280 : Forces 13 101 14 [1,2,0,5,8,0,7,11,12,9,6,4] [] Required := by
  refine splitGap ?_ step404518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404519⟩, True.intro⟩, True.intro⟩, step404520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256127 : Forces 13 101 13 [1,2,0,5,8,0,7,11,12,9,6,4] [] Required := by
  refine advance 3 5 ?_ step350280
  decide +kernel

theorem step168693 : Forces 13 101 12 [1,2,0,5,8,0,7,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step256124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256125⟩, True.intro⟩, True.intro⟩, step256126⟩, True.intro⟩, True.intro⟩, step256127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256128 : Forces 13 101 13 [1,2,0,5,8,0,7,0,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256129 : Forces 13 101 13 [1,2,12,5,8,0,7,0,11,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256130 : Forces 13 101 13 [1,2,0,5,8,12,7,0,11,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256131 : Forces 13 101 13 [1,2,0,5,8,0,7,12,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step168694 : Forces 13 101 12 [1,2,0,5,8,0,7,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step256128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256129⟩, True.intro⟩, True.intro⟩, step256130⟩, True.intro⟩, step256131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102800 : Forces 13 101 11 [1,2,0,5,8,0,7,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step168690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168691⟩, True.intro⟩, True.intro⟩, step168692⟩, True.intro⟩, step168693⟩, step168694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51761 : Forces 13 101 10 [1,2,0,5,8,0,7,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102800
  decide +kernel

theorem step23182 : Forces 13 101 9 [1,2,0,5,8,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step51756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51757⟩, True.intro⟩, True.intro⟩, step51758⟩, True.intro⟩, step51759⟩, step51760⟩, step51761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51762 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51763 : Forces 13 101 10 [1,2,9,5,0,8,7,0,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step168695 : Forces 13 101 12 [1,2,0,5,9,8,7,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step168696 : Forces 13 101 12 [1,2,11,5,9,8,7,0,0,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256132 : Forces 13 101 13 [1,2,0,5,9,8,7,11,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256133 : Forces 13 101 13 [1,2,12,5,9,8,7,11,0,0,6,4] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step256134 : Forces 13 101 13 [1,2,0,5,9,8,7,11,12,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256135 : Forces 13 101 13 [1,2,0,5,9,8,7,11,0,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168697 : Forces 13 101 12 [1,2,0,5,9,8,7,11,0,0,6,4] [] Required := by
  refine splitGap ?_ step256132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256134⟩, step256135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256136 : Forces 13 101 13 [1,2,0,5,9,8,7,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256137 : Forces 13 101 13 [1,2,12,5,9,8,7,0,11,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step350281 : Forces 13 101 14 [1,2,0,5,9,8,7,12,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350282 : Forces 13 101 14 [1,2,13,5,9,8,7,12,11,0,6,4] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step350283 : Forces 13 101 14 [1,2,0,5,9,8,7,12,11,13,6,4] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step256138 : Forces 13 101 13 [1,2,0,5,9,8,7,12,11,0,6,4] [] Required := by
  refine splitGap ?_ step350281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256139 : Forces 13 101 13 [1,2,0,5,9,8,7,0,11,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step168698 : Forces 13 101 12 [1,2,0,5,9,8,7,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step256136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256138⟩, True.intro⟩, step256139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168699 : Forces 13 101 12 [1,2,0,5,9,8,7,0,0,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step102801 : Forces 13 101 11 [1,2,0,5,9,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step168695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168697⟩, step168698⟩, step168699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51764 : Forces 13 101 10 [1,2,0,5,9,8,7,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102801
  decide +kernel

theorem step168700 : Forces 13 101 12 [1,2,0,5,0,8,7,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168701 : Forces 13 101 12 [1,2,11,5,0,8,7,9,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168702 : Forces 13 101 12 [1,2,0,5,11,8,7,9,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256140 : Forces 13 101 13 [1,2,0,5,0,8,7,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256141 : Forces 13 101 13 [1,2,12,5,0,8,7,9,11,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step256142 : Forces 13 101 13 [1,2,0,5,12,8,7,9,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step350284 : Forces 13 101 14 [1,2,0,5,0,8,7,9,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350285 : Forces 13 101 14 [1,2,13,5,0,8,7,9,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350286 : Forces 13 101 14 [1,2,0,5,13,8,7,9,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step256143 : Forces 13 101 13 [1,2,0,5,0,8,7,9,11,12,6,4] [] Required := by
  refine splitGap ?_ step350284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350285⟩, True.intro⟩, step350286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168703 : Forces 13 101 12 [1,2,0,5,0,8,7,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step256140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256141⟩, True.intro⟩, step256142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256144 : Forces 13 101 13 [1,2,0,5,0,8,7,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256145 : Forces 13 101 13 [1,2,12,5,0,8,7,9,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256146 : Forces 13 101 13 [1,2,0,5,12,8,7,9,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256147 : Forces 13 101 13 [1,2,0,5,0,8,7,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168704 : Forces 13 101 12 [1,2,0,5,0,8,7,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step256144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256145⟩, True.intro⟩, step256146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102802 : Forces 13 101 11 [1,2,0,5,0,8,7,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step168700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168701⟩, True.intro⟩, step168702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168703⟩, step168704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51765 : Forces 13 101 10 [1,2,0,5,0,8,7,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102802
  decide +kernel

theorem step168705 : Forces 13 101 12 [1,2,0,5,0,8,7,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168706 : Forces 13 101 12 [1,2,11,5,0,8,7,0,9,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step256148 : Forces 13 101 13 [1,2,0,5,11,8,7,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256149 : Forces 13 101 13 [1,2,12,5,11,8,7,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256150 : Forces 13 101 13 [1,2,0,5,11,8,7,12,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step256151 : Forces 13 101 13 [1,2,0,5,11,8,7,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step168707 : Forces 13 101 12 [1,2,0,5,11,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256150⟩, True.intro⟩, step256151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256152 : Forces 13 101 13 [1,2,0,5,0,8,7,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256153 : Forces 13 101 13 [1,2,12,5,0,8,7,11,9,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step256154 : Forces 13 101 13 [1,2,0,5,12,8,7,11,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step256155 : Forces 13 101 13 [1,2,0,5,0,8,7,11,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step168708 : Forces 13 101 12 [1,2,0,5,0,8,7,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step256152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256153⟩, True.intro⟩, step256154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256156 : Forces 13 101 13 [1,2,0,5,0,8,7,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256157 : Forces 13 101 13 [1,2,12,5,0,8,7,0,9,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256158 : Forces 13 101 13 [1,2,0,5,12,8,7,0,9,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256159 : Forces 13 101 13 [1,2,0,5,0,8,7,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168709 : Forces 13 101 12 [1,2,0,5,0,8,7,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step256156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256157⟩, True.intro⟩, step256158⟩, True.intro⟩, True.intro⟩, step256159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102803 : Forces 13 101 11 [1,2,0,5,0,8,7,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step168705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168706⟩, True.intro⟩, step168707⟩, True.intro⟩, True.intro⟩, step168708⟩, True.intro⟩, step168709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51766 : Forces 13 101 10 [1,2,0,5,0,8,7,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102803
  decide +kernel

theorem step51767 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23183 : Forces 13 101 9 [1,2,0,5,0,8,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step51762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51763⟩, True.intro⟩, step51764⟩, True.intro⟩, True.intro⟩, step51765⟩, step51766⟩, step51767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51768 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51769 : Forces 13 101 10 [1,2,9,5,0,0,7,8,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step168710 : Forces 13 101 12 [1,2,0,5,9,0,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168711 : Forces 13 101 12 [1,2,11,5,9,0,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256160 : Forces 13 101 13 [1,2,0,5,9,11,7,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256161 : Forces 13 101 13 [1,2,12,5,9,11,7,8,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256162 : Forces 13 101 13 [1,2,0,5,9,11,7,8,12,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step256163 : Forces 13 101 13 [1,2,0,5,9,11,7,8,0,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168712 : Forces 13 101 12 [1,2,0,5,9,11,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step256160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256162⟩, step256163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168713 : Forces 13 101 12 [1,2,0,5,9,0,7,8,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256164 : Forces 13 101 13 [1,2,0,5,9,0,7,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256165 : Forces 13 101 13 [1,2,12,5,9,0,7,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256166 : Forces 13 101 13 [1,2,0,5,9,12,7,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step256167 : Forces 13 101 13 [1,2,0,5,9,0,7,8,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168714 : Forces 13 101 12 [1,2,0,5,9,0,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step256164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256165⟩, True.intro⟩, True.intro⟩, step256166⟩, True.intro⟩, True.intro⟩, step256167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102804 : Forces 13 101 11 [1,2,0,5,9,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step168710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168711⟩, True.intro⟩, True.intro⟩, step168712⟩, True.intro⟩, True.intro⟩, step168713⟩, step168714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51770 : Forces 13 101 10 [1,2,0,5,9,0,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102804
  decide +kernel

theorem step168715 : Forces 13 101 12 [1,2,0,5,0,9,7,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168716 : Forces 13 101 12 [1,2,11,5,0,9,7,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step168717 : Forces 13 101 12 [1,2,0,5,11,9,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256168 : Forces 13 101 13 [1,2,0,5,0,9,7,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256169 : Forces 13 101 13 [1,2,12,5,0,9,7,8,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step256170 : Forces 13 101 13 [1,2,0,5,12,9,7,8,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350287 : Forces 13 101 14 [1,2,0,5,0,9,7,8,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350288 : Forces 13 101 14 [1,2,13,5,0,9,7,8,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350289 : Forces 13 101 14 [1,2,0,5,13,9,7,8,11,12,6,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step256171 : Forces 13 101 13 [1,2,0,5,0,9,7,8,11,12,6,4] [] Required := by
  refine splitGap ?_ step350287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350288⟩, True.intro⟩, step350289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168718 : Forces 13 101 12 [1,2,0,5,0,9,7,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step256168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256169⟩, True.intro⟩, step256170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256172 : Forces 13 101 13 [1,2,0,5,0,9,7,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256173 : Forces 13 101 13 [1,2,12,5,0,9,7,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256174 : Forces 13 101 13 [1,2,0,5,12,9,7,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step350290 : Forces 13 101 14 [1,2,0,5,0,9,7,8,12,11,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350291 : Forces 13 101 14 [1,2,13,5,0,9,7,8,12,11,6,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step350292 : Forces 13 101 14 [1,2,0,5,13,9,7,8,12,11,6,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step256175 : Forces 13 101 13 [1,2,0,5,0,9,7,8,12,11,6,4] [] Required := by
  refine splitGap ?_ step350290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350291⟩, True.intro⟩, step350292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168719 : Forces 13 101 12 [1,2,0,5,0,9,7,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step256172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256173⟩, True.intro⟩, step256174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102805 : Forces 13 101 11 [1,2,0,5,0,9,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step168715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168716⟩, True.intro⟩, step168717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168718⟩, step168719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51771 : Forces 13 101 10 [1,2,0,5,0,9,7,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102805
  decide +kernel

theorem step168720 : Forces 13 101 12 [1,2,0,5,0,0,7,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168721 : Forces 13 101 12 [1,2,11,5,0,0,7,8,9,0,6,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step168722 : Forces 13 101 12 [1,2,0,5,11,0,7,8,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256176 : Forces 13 101 13 [1,2,0,5,0,11,7,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256177 : Forces 13 101 13 [1,2,12,5,0,11,7,8,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step256178 : Forces 13 101 13 [1,2,0,5,12,11,7,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256179 : Forces 13 101 13 [1,2,0,5,0,11,7,8,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168723 : Forces 13 101 12 [1,2,0,5,0,11,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256177⟩, True.intro⟩, step256178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168724 : Forces 13 101 12 [1,2,0,5,0,0,7,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step102806 : Forces 13 101 11 [1,2,0,5,0,0,7,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step168720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168721⟩, True.intro⟩, step168722⟩, step168723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51772 : Forces 13 101 10 [1,2,0,5,0,0,7,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102806
  decide +kernel

theorem step51773 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23184 : Forces 13 101 9 [1,2,0,5,0,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step51768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51769⟩, True.intro⟩, step51770⟩, step51771⟩, True.intro⟩, True.intro⟩, step51772⟩, step51773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51774 : Forces 13 101 10 [1,2,0,5,0,0,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51775 : Forces 13 101 10 [1,2,9,5,0,0,7,0,8,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step168725 : Forces 13 101 12 [1,2,0,5,9,0,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168726 : Forces 13 101 12 [1,2,11,5,9,0,7,0,8,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256180 : Forces 13 101 13 [1,2,0,5,9,11,7,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256181 : Forces 13 101 13 [1,2,12,5,9,11,7,0,8,0,6,4] [] Required := by
  refine collision 0 4 4 6 20 ?_
  decide +kernel

theorem step256182 : Forces 13 101 13 [1,2,0,5,9,11,7,12,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step256183 : Forces 13 101 13 [1,2,0,5,9,11,7,0,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168727 : Forces 13 101 12 [1,2,0,5,9,11,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step256180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256182⟩, True.intro⟩, step256183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168728 : Forces 13 101 12 [1,2,0,5,9,0,7,11,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step256184 : Forces 13 101 13 [1,2,0,5,9,0,7,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256185 : Forces 13 101 13 [1,2,12,5,9,0,7,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256186 : Forces 13 101 13 [1,2,0,5,9,12,7,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step256187 : Forces 13 101 13 [1,2,0,5,9,0,7,12,8,11,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168729 : Forces 13 101 12 [1,2,0,5,9,0,7,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step256184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256185⟩, True.intro⟩, True.intro⟩, step256186⟩, True.intro⟩, step256187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102807 : Forces 13 101 11 [1,2,0,5,9,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step168725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168726⟩, True.intro⟩, True.intro⟩, step168727⟩, True.intro⟩, step168728⟩, True.intro⟩, step168729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51776 : Forces 13 101 10 [1,2,0,5,9,0,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102807
  decide +kernel

theorem step168730 : Forces 13 101 12 [1,2,0,5,0,9,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168731 : Forces 13 101 12 [1,2,11,5,0,9,7,0,8,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step168732 : Forces 13 101 12 [1,2,0,5,11,9,7,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256188 : Forces 13 101 13 [1,2,0,5,0,9,7,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256189 : Forces 13 101 13 [1,2,12,5,0,9,7,11,8,0,6,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step256190 : Forces 13 101 13 [1,2,0,5,12,9,7,11,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256191 : Forces 13 101 13 [1,2,0,5,0,9,7,11,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step168733 : Forces 13 101 12 [1,2,0,5,0,9,7,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256189⟩, True.intro⟩, step256190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256192 : Forces 13 101 13 [1,2,0,5,0,9,7,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256193 : Forces 13 101 13 [1,2,12,5,0,9,7,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256194 : Forces 13 101 13 [1,2,0,5,12,9,7,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step256195 : Forces 13 101 13 [1,2,0,5,0,9,7,12,8,11,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168734 : Forces 13 101 12 [1,2,0,5,0,9,7,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step256192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256193⟩, True.intro⟩, step256194⟩, True.intro⟩, True.intro⟩, step256195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102808 : Forces 13 101 11 [1,2,0,5,0,9,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step168730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168731⟩, True.intro⟩, step168732⟩, True.intro⟩, True.intro⟩, step168733⟩, True.intro⟩, step168734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51777 : Forces 13 101 10 [1,2,0,5,0,9,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102808
  decide +kernel

theorem step168735 : Forces 13 101 12 [1,2,0,5,0,0,7,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168736 : Forces 13 101 12 [1,2,11,5,0,0,7,9,8,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168737 : Forces 13 101 12 [1,2,0,5,11,0,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256196 : Forces 13 101 13 [1,2,0,5,0,11,7,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256197 : Forces 13 101 13 [1,2,12,5,0,11,7,9,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step256198 : Forces 13 101 13 [1,2,0,5,12,11,7,9,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256199 : Forces 13 101 13 [1,2,0,5,0,11,7,9,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168738 : Forces 13 101 12 [1,2,0,5,0,11,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256197⟩, True.intro⟩, step256198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168739 : Forces 13 101 12 [1,2,0,5,0,0,7,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step102809 : Forces 13 101 11 [1,2,0,5,0,0,7,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step168735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168736⟩, True.intro⟩, step168737⟩, step168738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51778 : Forces 13 101 10 [1,2,0,5,0,0,7,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102809
  decide +kernel

theorem step168740 : Forces 13 101 12 [1,2,0,5,0,0,7,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step168741 : Forces 13 101 12 [1,2,11,5,0,0,7,0,8,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step256200 : Forces 13 101 13 [1,2,0,5,11,0,7,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256201 : Forces 13 101 13 [1,2,12,5,11,0,7,0,8,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256202 : Forces 13 101 13 [1,2,0,5,11,12,7,0,8,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256203 : Forces 13 101 13 [1,2,0,5,11,0,7,12,8,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step168742 : Forces 13 101 12 [1,2,0,5,11,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step256200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256201⟩, True.intro⟩, True.intro⟩, step256202⟩, True.intro⟩, step256203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256204 : Forces 13 101 13 [1,2,0,5,0,11,7,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256205 : Forces 13 101 13 [1,2,12,5,0,11,7,0,8,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256206 : Forces 13 101 13 [1,2,0,5,12,11,7,0,8,9,6,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step256207 : Forces 13 101 13 [1,2,0,5,0,11,7,12,8,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step168743 : Forces 13 101 12 [1,2,0,5,0,11,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step256204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256205⟩, True.intro⟩, step256206⟩, True.intro⟩, True.intro⟩, step256207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168744 : Forces 13 101 12 [1,2,0,5,0,0,7,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step102810 : Forces 13 101 11 [1,2,0,5,0,0,7,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step168740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168741⟩, True.intro⟩, step168742⟩, step168743⟩, True.intro⟩, step168744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51779 : Forces 13 101 10 [1,2,0,5,0,0,7,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102810
  decide +kernel

theorem step23185 : Forces 13 101 9 [1,2,0,5,0,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step51774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51775⟩, True.intro⟩, step51776⟩, step51777⟩, True.intro⟩, step51778⟩, True.intro⟩, step51779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51780 : Forces 13 101 10 [1,2,0,5,0,0,7,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51781 : Forces 13 101 10 [1,2,9,5,0,0,7,0,0,8,6,4] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step51782 : Forces 13 101 10 [1,2,0,5,9,0,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step168745 : Forces 13 101 12 [1,2,0,5,0,9,7,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step168746 : Forces 13 101 12 [1,2,11,5,0,9,7,0,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168747 : Forces 13 101 12 [1,2,0,5,11,9,7,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step168748 : Forces 13 101 12 [1,2,0,5,0,9,7,11,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step256208 : Forces 13 101 13 [1,2,0,5,0,9,7,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256209 : Forces 13 101 13 [1,2,12,5,0,9,7,0,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350293 : Forces 13 101 14 [1,2,0,5,12,9,7,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350294 : Forces 13 101 14 [1,2,13,5,12,9,7,0,11,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350295 : Forces 13 101 14 [1,2,0,5,12,9,7,13,11,8,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step256210 : Forces 13 101 13 [1,2,0,5,12,9,7,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step350293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256211 : Forces 13 101 13 [1,2,0,5,0,9,7,12,11,8,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step168749 : Forces 13 101 12 [1,2,0,5,0,9,7,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step256208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256209⟩, True.intro⟩, step256210⟩, True.intro⟩, True.intro⟩, step256211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102811 : Forces 13 101 11 [1,2,0,5,0,9,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step168745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168746⟩, True.intro⟩, step168747⟩, True.intro⟩, True.intro⟩, step168748⟩, step168749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51783 : Forces 13 101 10 [1,2,0,5,0,9,7,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102811
  decide +kernel

theorem step168750 : Forces 13 101 12 [1,2,0,5,0,0,7,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step168751 : Forces 13 101 12 [1,2,11,5,0,0,7,9,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168752 : Forces 13 101 12 [1,2,0,5,11,0,7,9,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168753 : Forces 13 101 12 [1,2,0,5,0,11,7,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168754 : Forces 13 101 12 [1,2,0,5,0,0,7,9,11,8,6,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step102812 : Forces 13 101 11 [1,2,0,5,0,0,7,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step168750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168751⟩, True.intro⟩, step168752⟩, step168753⟩, True.intro⟩, True.intro⟩, step168754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51784 : Forces 13 101 10 [1,2,0,5,0,0,7,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102812
  decide +kernel

theorem step168755 : Forces 13 101 12 [1,2,0,5,0,0,7,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step168756 : Forces 13 101 12 [1,2,11,5,0,0,7,0,9,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step256212 : Forces 13 101 13 [1,2,0,5,11,0,7,0,9,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256213 : Forces 13 101 13 [1,2,12,5,11,0,7,0,9,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step256214 : Forces 13 101 13 [1,2,0,5,11,12,7,0,9,8,6,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step256215 : Forces 13 101 13 [1,2,0,5,11,0,7,12,9,8,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168757 : Forces 13 101 12 [1,2,0,5,11,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step256212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256213⟩, True.intro⟩, True.intro⟩, step256214⟩, True.intro⟩, step256215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168758 : Forces 13 101 12 [1,2,0,5,0,11,7,0,9,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168759 : Forces 13 101 12 [1,2,0,5,0,0,7,11,9,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step102813 : Forces 13 101 11 [1,2,0,5,0,0,7,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step168755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168756⟩, True.intro⟩, step168757⟩, step168758⟩, True.intro⟩, step168759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51785 : Forces 13 101 10 [1,2,0,5,0,0,7,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102813
  decide +kernel

theorem step23186 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step51780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51781⟩, True.intro⟩, step51782⟩, step51783⟩, True.intro⟩, step51784⟩, step51785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10721 : Forces 13 101 8 [1,2,0,5,0,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23181⟩, True.intro⟩, step23182⟩, step23183⟩, True.intro⟩, step23184⟩, step23185⟩, step23186⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
