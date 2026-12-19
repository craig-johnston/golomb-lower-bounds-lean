import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45494 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step45495 : Forces 13 101 9 [2,1,8,0,0,7,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157039 : Forces 13 101 11 [2,1,0,8,0,7,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157040 : Forces 13 101 11 [2,1,10,8,0,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step239320 : Forces 13 101 12 [2,1,0,8,10,7,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239321 : Forces 13 101 12 [2,1,11,8,10,7,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step239322 : Forces 13 101 12 [2,1,0,8,10,7,6,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step334748 : Forces 13 101 13 [2,1,0,8,10,7,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334749 : Forces 13 101 13 [2,1,12,8,10,7,6,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334750 : Forces 13 101 13 [2,1,0,8,10,7,6,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step334751 : Forces 13 101 13 [2,1,0,8,10,7,6,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239323 : Forces 13 101 12 [2,1,0,8,10,7,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334750⟩, True.intro⟩, step334751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334752 : Forces 13 101 13 [2,1,0,8,10,7,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334753 : Forces 13 101 13 [2,1,12,8,10,7,6,0,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334754 : Forces 13 101 13 [2,1,0,8,10,7,6,12,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334755 : Forces 13 101 13 [2,1,0,8,10,7,6,0,12,11,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step239324 : Forces 13 101 12 [2,1,0,8,10,7,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step334752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334754⟩, step334755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157041 : Forces 13 101 11 [2,1,0,8,10,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239322⟩, step239323⟩, step239324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239325 : Forces 13 101 12 [2,1,0,8,0,7,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239326 : Forces 13 101 12 [2,1,11,8,0,7,6,10,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step334756 : Forces 13 101 13 [2,1,0,8,11,7,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334757 : Forces 13 101 13 [2,1,12,8,11,7,6,10,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step429344 : Forces 13 101 15 [2,1,0,8,11,7,6,10,12,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429345 : Forces 13 101 15 [2,1,14,8,11,7,6,10,12,0,5,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step429346 : Forces 13 101 15 [2,1,0,8,11,7,6,10,12,14,5,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step396726 : Forces 13 101 14 [2,1,0,8,11,7,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step429344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334758 : Forces 13 101 13 [2,1,0,8,11,7,6,10,12,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396726
  decide +kernel

theorem step429347 : Forces 13 101 15 [2,1,0,8,11,7,6,10,0,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429348 : Forces 13 101 15 [2,1,14,8,11,7,6,10,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429349 : Forces 13 101 15 [2,1,0,8,11,7,6,10,14,12,5,4] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step396727 : Forces 13 101 14 [2,1,0,8,11,7,6,10,0,12,5,4] [] Required := by
  refine splitGap ?_ step429347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334759 : Forces 13 101 13 [2,1,0,8,11,7,6,10,0,12,5,4] [] Required := by
  refine advance 5 7 ?_ step396727
  decide +kernel

theorem step239327 : Forces 13 101 12 [2,1,0,8,11,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334758⟩, step334759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334760 : Forces 13 101 13 [2,1,0,8,0,7,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334761 : Forces 13 101 13 [2,1,12,8,0,7,6,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step334762 : Forces 13 101 13 [2,1,0,8,12,7,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334763 : Forces 13 101 13 [2,1,0,8,0,7,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239328 : Forces 13 101 12 [2,1,0,8,0,7,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334761⟩, True.intro⟩, step334762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239329 : Forces 13 101 12 [2,1,0,8,0,7,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157042 : Forces 13 101 11 [2,1,0,8,0,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239326⟩, True.intro⟩, step239327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239328⟩, step239329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239330 : Forces 13 101 12 [2,1,0,8,0,7,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239331 : Forces 13 101 12 [2,1,11,8,0,7,6,0,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334764 : Forces 13 101 13 [2,1,0,8,11,7,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334765 : Forces 13 101 13 [2,1,12,8,11,7,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334766 : Forces 13 101 13 [2,1,0,8,11,7,6,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step429350 : Forces 13 101 15 [2,1,0,8,11,7,6,0,10,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429351 : Forces 13 101 15 [2,1,14,8,11,7,6,0,10,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429352 : Forces 13 101 15 [2,1,0,8,11,7,6,14,10,12,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step396728 : Forces 13 101 14 [2,1,0,8,11,7,6,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step429350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334767 : Forces 13 101 13 [2,1,0,8,11,7,6,0,10,12,5,4] [] Required := by
  refine advance 5 7 ?_ step396728
  decide +kernel

theorem step239332 : Forces 13 101 12 [2,1,0,8,11,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334766⟩, True.intro⟩, step334767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334768 : Forces 13 101 13 [2,1,0,8,0,7,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334769 : Forces 13 101 13 [2,1,12,8,0,7,6,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step334770 : Forces 13 101 13 [2,1,0,8,12,7,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334771 : Forces 13 101 13 [2,1,0,8,0,7,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239333 : Forces 13 101 12 [2,1,0,8,0,7,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334769⟩, True.intro⟩, step334770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334772 : Forces 13 101 13 [2,1,0,8,0,7,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334773 : Forces 13 101 13 [2,1,12,8,0,7,6,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334774 : Forces 13 101 13 [2,1,0,8,12,7,6,0,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334775 : Forces 13 101 13 [2,1,0,8,0,7,6,12,10,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step239334 : Forces 13 101 12 [2,1,0,8,0,7,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334773⟩, True.intro⟩, step334774⟩, True.intro⟩, True.intro⟩, step334775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157043 : Forces 13 101 11 [2,1,0,8,0,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239331⟩, True.intro⟩, step239332⟩, True.intro⟩, True.intro⟩, step239333⟩, True.intro⟩, step239334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239335 : Forces 13 101 12 [2,1,0,8,0,7,6,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step239336 : Forces 13 101 12 [2,1,11,8,0,7,6,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step239337 : Forces 13 101 12 [2,1,0,8,11,7,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334776 : Forces 13 101 13 [2,1,0,8,0,7,6,11,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334777 : Forces 13 101 13 [2,1,12,8,0,7,6,11,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334778 : Forces 13 101 13 [2,1,0,8,12,7,6,11,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step429353 : Forces 13 101 15 [2,1,0,8,0,7,6,11,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429354 : Forces 13 101 15 [2,1,14,8,0,7,6,11,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429355 : Forces 13 101 15 [2,1,0,8,14,7,6,11,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396729 : Forces 13 101 14 [2,1,0,8,0,7,6,11,12,10,5,4] [] Required := by
  refine splitGap ?_ step429353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429354⟩, True.intro⟩, step429355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334779 : Forces 13 101 13 [2,1,0,8,0,7,6,11,12,10,5,4] [] Required := by
  refine advance 5 7 ?_ step396729
  decide +kernel

theorem step239338 : Forces 13 101 12 [2,1,0,8,0,7,6,11,0,10,5,4] [] Required := by
  refine splitGap ?_ step334776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334777⟩, True.intro⟩, step334778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334780 : Forces 13 101 13 [2,1,0,8,0,7,6,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334781 : Forces 13 101 13 [2,1,12,8,0,7,6,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334782 : Forces 13 101 13 [2,1,0,8,12,7,6,0,11,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step429356 : Forces 13 101 15 [2,1,0,8,0,7,6,12,11,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429357 : Forces 13 101 15 [2,1,14,8,0,7,6,12,11,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429358 : Forces 13 101 15 [2,1,0,8,14,7,6,12,11,10,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step396730 : Forces 13 101 14 [2,1,0,8,0,7,6,12,11,10,5,4] [] Required := by
  refine splitGap ?_ step429356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429357⟩, True.intro⟩, step429358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334783 : Forces 13 101 13 [2,1,0,8,0,7,6,12,11,10,5,4] [] Required := by
  refine advance 5 7 ?_ step396730
  decide +kernel

theorem step239339 : Forces 13 101 12 [2,1,0,8,0,7,6,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step334780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334781⟩, True.intro⟩, step334782⟩, True.intro⟩, True.intro⟩, step334783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157044 : Forces 13 101 11 [2,1,0,8,0,7,6,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step239335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239336⟩, True.intro⟩, step239337⟩, True.intro⟩, True.intro⟩, step239338⟩, step239339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93689 : Forces 13 101 10 [2,1,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step157039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157040⟩, True.intro⟩, step157041⟩, True.intro⟩, True.intro⟩, step157042⟩, step157043⟩, step157044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45496 : Forces 13 101 9 [2,1,0,8,0,7,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93689
  decide +kernel

theorem step157045 : Forces 13 101 11 [2,1,0,0,8,7,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157046 : Forces 13 101 11 [2,1,10,0,8,7,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step239340 : Forces 13 101 12 [2,1,0,10,8,7,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239341 : Forces 13 101 12 [2,1,11,10,8,7,6,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step334784 : Forces 13 101 13 [2,1,0,10,8,7,6,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334785 : Forces 13 101 13 [2,1,12,10,8,7,6,11,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334786 : Forces 13 101 13 [2,1,0,10,8,7,6,11,12,0,5,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step334787 : Forces 13 101 13 [2,1,0,10,8,7,6,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239342 : Forces 13 101 12 [2,1,0,10,8,7,6,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step334784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334786⟩, step334787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334788 : Forces 13 101 13 [2,1,0,10,8,7,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334789 : Forces 13 101 13 [2,1,12,10,8,7,6,0,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334790 : Forces 13 101 13 [2,1,0,10,8,7,6,12,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334791 : Forces 13 101 13 [2,1,0,10,8,7,6,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239343 : Forces 13 101 12 [2,1,0,10,8,7,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334790⟩, True.intro⟩, step334791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334792 : Forces 13 101 13 [2,1,0,10,8,7,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334793 : Forces 13 101 13 [2,1,12,10,8,7,6,0,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334794 : Forces 13 101 13 [2,1,0,10,8,7,6,12,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step429359 : Forces 13 101 15 [2,1,0,10,8,7,6,0,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429360 : Forces 13 101 15 [2,1,14,10,8,7,6,0,12,11,5,4] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step429361 : Forces 13 101 15 [2,1,0,10,8,7,6,14,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step396731 : Forces 13 101 14 [2,1,0,10,8,7,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step429359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334795 : Forces 13 101 13 [2,1,0,10,8,7,6,0,12,11,5,4] [] Required := by
  refine advance 5 7 ?_ step396731
  decide +kernel

theorem step239344 : Forces 13 101 12 [2,1,0,10,8,7,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step334792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334794⟩, step334795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157047 : Forces 13 101 11 [2,1,0,10,8,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239342⟩, step239343⟩, step239344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239345 : Forces 13 101 12 [2,1,0,0,8,7,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239346 : Forces 13 101 12 [2,1,11,0,8,7,6,10,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step334796 : Forces 13 101 13 [2,1,0,11,8,7,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334797 : Forces 13 101 13 [2,1,12,11,8,7,6,10,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step334798 : Forces 13 101 13 [2,1,0,11,8,7,6,10,12,0,5,4] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step334799 : Forces 13 101 13 [2,1,0,11,8,7,6,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239347 : Forces 13 101 12 [2,1,0,11,8,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334798⟩, step334799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239348 : Forces 13 101 12 [2,1,0,0,8,7,6,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step239349 : Forces 13 101 12 [2,1,0,0,8,7,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157048 : Forces 13 101 11 [2,1,0,0,8,7,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239346⟩, step239347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239348⟩, step239349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239350 : Forces 13 101 12 [2,1,0,0,8,7,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239351 : Forces 13 101 12 [2,1,11,0,8,7,6,0,10,0,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step334800 : Forces 13 101 13 [2,1,0,11,8,7,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334801 : Forces 13 101 13 [2,1,12,11,8,7,6,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step429362 : Forces 13 101 15 [2,1,0,11,8,7,6,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429363 : Forces 13 101 15 [2,1,14,11,8,7,6,12,10,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step429364 : Forces 13 101 15 [2,1,0,11,8,7,6,12,10,14,5,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step396732 : Forces 13 101 14 [2,1,0,11,8,7,6,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step429362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334802 : Forces 13 101 13 [2,1,0,11,8,7,6,12,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396732
  decide +kernel

theorem step334803 : Forces 13 101 13 [2,1,0,11,8,7,6,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239352 : Forces 13 101 12 [2,1,0,11,8,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334802⟩, True.intro⟩, step334803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239353 : Forces 13 101 12 [2,1,0,0,8,7,6,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step239354 : Forces 13 101 12 [2,1,0,0,8,7,6,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step157049 : Forces 13 101 11 [2,1,0,0,8,7,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239351⟩, step239352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239353⟩, True.intro⟩, step239354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157050 : Forces 13 101 11 [2,1,0,0,8,7,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93690 : Forces 13 101 10 [2,1,0,0,8,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step157045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157046⟩, step157047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157048⟩, step157049⟩, step157050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45497 : Forces 13 101 9 [2,1,0,0,8,7,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93690
  decide +kernel

theorem step157051 : Forces 13 101 11 [2,1,0,0,0,7,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157052 : Forces 13 101 11 [2,1,10,0,0,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step239355 : Forces 13 101 12 [2,1,0,10,0,7,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239356 : Forces 13 101 12 [2,1,11,10,0,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239357 : Forces 13 101 12 [2,1,0,10,11,7,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334804 : Forces 13 101 13 [2,1,0,10,0,7,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334805 : Forces 13 101 13 [2,1,12,10,0,7,6,8,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step334806 : Forces 13 101 13 [2,1,0,10,12,7,6,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334807 : Forces 13 101 13 [2,1,0,10,0,7,6,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239358 : Forces 13 101 12 [2,1,0,10,0,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334805⟩, True.intro⟩, step334806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334808 : Forces 13 101 13 [2,1,0,10,0,7,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334809 : Forces 13 101 13 [2,1,12,10,0,7,6,8,0,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step443340 : Forces 13 101 16 [2,1,0,10,12,7,6,8,0,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443341 : Forces 13 101 16 [2,1,15,10,12,7,6,8,0,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443342 : Forces 13 101 16 [2,1,0,10,12,7,6,8,15,11,5,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step429365 : Forces 13 101 15 [2,1,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step443340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396733 : Forces 13 101 14 [2,1,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine advance 6 8 ?_ step429365
  decide +kernel

theorem step334810 : Forces 13 101 13 [2,1,0,10,12,7,6,8,0,11,5,4] [] Required := by
  refine advance 5 7 ?_ step396733
  decide +kernel

theorem step334811 : Forces 13 101 13 [2,1,0,10,0,7,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239359 : Forces 13 101 12 [2,1,0,10,0,7,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step334808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334809⟩, True.intro⟩, step334810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157053 : Forces 13 101 11 [2,1,0,10,0,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239356⟩, True.intro⟩, step239357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239358⟩, step239359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239360 : Forces 13 101 12 [2,1,0,0,10,7,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239361 : Forces 13 101 12 [2,1,11,0,10,7,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239362 : Forces 13 101 12 [2,1,0,11,10,7,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334812 : Forces 13 101 13 [2,1,0,0,10,7,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334813 : Forces 13 101 13 [2,1,12,0,10,7,6,8,11,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step443343 : Forces 13 101 16 [2,1,0,12,10,7,6,8,11,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443344 : Forces 13 101 16 [2,1,15,12,10,7,6,8,11,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48b520528e),(2,p 0x5294)] ?_
  decide +kernel

theorem step443345 : Forces 13 101 16 [2,1,0,12,10,7,6,8,11,15,5,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step429366 : Forces 13 101 15 [2,1,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step443343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396734 : Forces 13 101 14 [2,1,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine advance 6 8 ?_ step429366
  decide +kernel

theorem step334814 : Forces 13 101 13 [2,1,0,12,10,7,6,8,11,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396734
  decide +kernel

theorem step334815 : Forces 13 101 13 [2,1,0,0,10,7,6,8,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239363 : Forces 13 101 12 [2,1,0,0,10,7,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334813⟩, step334814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239364 : Forces 13 101 12 [2,1,0,0,10,7,6,8,0,11,5,4] [] Required := by
  refine priced 10006 [(385,p 0x64c4a0624e2d2612929134618828c2),(1923,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157054 : Forces 13 101 11 [2,1,0,0,10,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239361⟩, step239362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239363⟩, step239364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239365 : Forces 13 101 12 [2,1,0,0,0,7,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239366 : Forces 13 101 12 [2,1,11,0,0,7,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334816 : Forces 13 101 13 [2,1,0,11,0,7,6,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334817 : Forces 13 101 13 [2,1,12,11,0,7,6,8,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step443346 : Forces 13 101 16 [2,1,0,11,12,7,6,8,10,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443347 : Forces 13 101 16 [2,1,15,11,12,7,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step443348 : Forces 13 101 16 [2,1,0,11,12,7,6,8,10,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step429367 : Forces 13 101 15 [2,1,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step443346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396735 : Forces 13 101 14 [2,1,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine advance 6 8 ?_ step429367
  decide +kernel

theorem step334818 : Forces 13 101 13 [2,1,0,11,12,7,6,8,10,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396735
  decide +kernel

theorem step334819 : Forces 13 101 13 [2,1,0,11,0,7,6,8,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239367 : Forces 13 101 12 [2,1,0,11,0,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334817⟩, True.intro⟩, step334818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239368 : Forces 13 101 12 [2,1,0,0,11,7,6,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239369 : Forces 13 101 12 [2,1,0,0,0,7,6,8,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step157055 : Forces 13 101 11 [2,1,0,0,0,7,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step239365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239366⟩, step239367⟩, step239368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239370 : Forces 13 101 12 [2,1,0,0,0,7,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step239371 : Forces 13 101 12 [2,1,11,0,0,7,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334820 : Forces 13 101 13 [2,1,0,11,0,7,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334821 : Forces 13 101 13 [2,1,12,11,0,7,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334822 : Forces 13 101 13 [2,1,0,11,12,7,6,8,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step334823 : Forces 13 101 13 [2,1,0,11,0,7,6,8,12,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239372 : Forces 13 101 12 [2,1,0,11,0,7,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334821⟩, True.intro⟩, step334822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239373 : Forces 13 101 12 [2,1,0,0,11,7,6,8,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step239374 : Forces 13 101 12 [2,1,0,0,0,7,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step157056 : Forces 13 101 11 [2,1,0,0,0,7,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step239370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239371⟩, step239372⟩, step239373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93691 : Forces 13 101 10 [2,1,0,0,0,7,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step157051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157052⟩, step157053⟩, step157054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157055⟩, step157056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45498 : Forces 13 101 9 [2,1,0,0,0,7,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93691
  decide +kernel

theorem step157057 : Forces 13 101 11 [2,1,0,0,0,7,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157058 : Forces 13 101 11 [2,1,10,0,0,7,6,0,8,0,5,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step239375 : Forces 13 101 12 [2,1,0,10,0,7,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239376 : Forces 13 101 12 [2,1,11,10,0,7,6,0,8,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step334824 : Forces 13 101 13 [2,1,0,10,11,7,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334825 : Forces 13 101 13 [2,1,12,10,11,7,6,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334826 : Forces 13 101 13 [2,1,0,10,11,7,6,12,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334827 : Forces 13 101 13 [2,1,0,10,11,7,6,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239377 : Forces 13 101 12 [2,1,0,10,11,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334826⟩, True.intro⟩, step334827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334828 : Forces 13 101 13 [2,1,0,10,0,7,6,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334829 : Forces 13 101 13 [2,1,12,10,0,7,6,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step334830 : Forces 13 101 13 [2,1,0,10,12,7,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334831 : Forces 13 101 13 [2,1,0,10,0,7,6,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239378 : Forces 13 101 12 [2,1,0,10,0,7,6,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334829⟩, True.intro⟩, step334830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334832 : Forces 13 101 13 [2,1,0,10,0,7,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334833 : Forces 13 101 13 [2,1,12,10,0,7,6,0,8,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step334834 : Forces 13 101 13 [2,1,0,10,12,7,6,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step334835 : Forces 13 101 13 [2,1,0,10,0,7,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239379 : Forces 13 101 12 [2,1,0,10,0,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334833⟩, True.intro⟩, step334834⟩, True.intro⟩, True.intro⟩, step334835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157059 : Forces 13 101 11 [2,1,0,10,0,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239376⟩, True.intro⟩, step239377⟩, True.intro⟩, True.intro⟩, step239378⟩, True.intro⟩, step239379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239380 : Forces 13 101 12 [2,1,0,0,10,7,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239381 : Forces 13 101 12 [2,1,11,0,10,7,6,0,8,0,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step334836 : Forces 13 101 13 [2,1,0,11,10,7,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334837 : Forces 13 101 13 [2,1,12,11,10,7,6,0,8,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step429368 : Forces 13 101 15 [2,1,0,11,10,7,6,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429369 : Forces 13 101 15 [2,1,14,11,10,7,6,12,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step429370 : Forces 13 101 15 [2,1,0,11,10,7,6,12,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396736 : Forces 13 101 14 [2,1,0,11,10,7,6,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step429368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334838 : Forces 13 101 13 [2,1,0,11,10,7,6,12,8,0,5,4] [] Required := by
  refine advance 5 7 ?_ step396736
  decide +kernel

theorem step334839 : Forces 13 101 13 [2,1,0,11,10,7,6,0,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239382 : Forces 13 101 12 [2,1,0,11,10,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334838⟩, True.intro⟩, step334839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239383 : Forces 13 101 12 [2,1,0,0,10,7,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step334840 : Forces 13 101 13 [2,1,0,0,10,7,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step334841 : Forces 13 101 13 [2,1,12,0,10,7,6,0,8,11,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step429371 : Forces 13 101 15 [2,1,0,12,10,7,6,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429372 : Forces 13 101 15 [2,1,14,12,10,7,6,0,8,11,5,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step429373 : Forces 13 101 15 [2,1,0,12,10,7,6,14,8,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step396737 : Forces 13 101 14 [2,1,0,12,10,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step429371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334842 : Forces 13 101 13 [2,1,0,12,10,7,6,0,8,11,5,4] [] Required := by
  refine advance 5 7 ?_ step396737
  decide +kernel

theorem step334843 : Forces 13 101 13 [2,1,0,0,10,7,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239384 : Forces 13 101 12 [2,1,0,0,10,7,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334841⟩, step334842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157060 : Forces 13 101 11 [2,1,0,0,10,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239381⟩, step239382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239383⟩, True.intro⟩, step239384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239385 : Forces 13 101 12 [2,1,0,0,0,7,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239386 : Forces 13 101 12 [2,1,11,0,0,7,6,10,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step334844 : Forces 13 101 13 [2,1,0,11,0,7,6,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334845 : Forces 13 101 13 [2,1,12,11,0,7,6,10,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step334846 : Forces 13 101 13 [2,1,0,11,12,7,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step334847 : Forces 13 101 13 [2,1,0,11,0,7,6,10,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239387 : Forces 13 101 12 [2,1,0,11,0,7,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step334844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334845⟩, True.intro⟩, step334846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239388 : Forces 13 101 12 [2,1,0,0,11,7,6,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239389 : Forces 13 101 12 [2,1,0,0,0,7,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157061 : Forces 13 101 11 [2,1,0,0,0,7,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step239385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239386⟩, step239387⟩, step239388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239390 : Forces 13 101 12 [2,1,0,0,0,7,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step239391 : Forces 13 101 12 [2,1,11,0,0,7,6,0,8,10,5,4] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step239392 : Forces 13 101 12 [2,1,0,11,0,7,6,0,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step239393 : Forces 13 101 12 [2,1,0,0,11,7,6,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step239394 : Forces 13 101 12 [2,1,0,0,0,7,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step157062 : Forces 13 101 11 [2,1,0,0,0,7,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step239390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239391⟩, step239392⟩, step239393⟩, True.intro⟩, True.intro⟩, step239394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93692 : Forces 13 101 10 [2,1,0,0,0,7,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step157057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157058⟩, step157059⟩, step157060⟩, True.intro⟩, True.intro⟩, step157061⟩, True.intro⟩, step157062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45499 : Forces 13 101 9 [2,1,0,0,0,7,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93692
  decide +kernel

theorem step45500 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step20060 : Forces 13 101 8 [2,1,0,0,0,7,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45495⟩, step45496⟩, step45497⟩, True.intro⟩, True.intro⟩, step45498⟩, step45499⟩, step45500⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
