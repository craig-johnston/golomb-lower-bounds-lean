import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23614 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23615 : Forces 13 101 9 [1,2,8,7,0,5,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52740 : Forces 13 101 10 [1,2,0,7,8,5,0,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step52741 : Forces 13 101 10 [1,2,9,7,8,5,0,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step52742 : Forces 13 101 10 [1,2,0,7,8,5,9,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step52743 : Forces 13 101 10 [1,2,0,7,8,5,0,9,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step169328 : Forces 13 101 12 [1,2,0,7,8,5,0,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169329 : Forces 13 101 12 [1,2,11,7,8,5,0,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step256922 : Forces 13 101 13 [1,2,0,7,8,5,11,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256923 : Forces 13 101 13 [1,2,12,7,8,5,11,0,9,0,6,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step256924 : Forces 13 101 13 [1,2,0,7,8,5,11,12,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256925 : Forces 13 101 13 [1,2,0,7,8,5,11,0,9,12,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step169330 : Forces 13 101 12 [1,2,0,7,8,5,11,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256924⟩, True.intro⟩, step256925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169331 : Forces 13 101 12 [1,2,0,7,8,5,0,11,9,0,6,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step169332 : Forces 13 101 12 [1,2,0,7,8,5,0,0,9,11,6,4] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step103759 : Forces 13 101 11 [1,2,0,7,8,5,0,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169330⟩, step169331⟩, True.intro⟩, step169332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52744 : Forces 13 101 10 [1,2,0,7,8,5,0,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103759
  decide +kernel

theorem step52745 : Forces 13 101 10 [1,2,0,7,8,5,0,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step23616 : Forces 13 101 9 [1,2,0,7,8,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52742⟩, step52743⟩, step52744⟩, step52745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52746 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52747 : Forces 13 101 10 [1,2,9,7,0,5,8,0,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step169333 : Forces 13 101 12 [1,2,0,7,9,5,8,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169334 : Forces 13 101 12 [1,2,11,7,9,5,8,0,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step169335 : Forces 13 101 12 [1,2,0,7,9,5,8,11,0,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x32c96940949c4a4c34618830c2),(555,p 0xcaa4a5024418820c2),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step256926 : Forces 13 101 13 [1,2,0,7,9,5,8,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256927 : Forces 13 101 13 [1,2,12,7,9,5,8,0,11,0,6,4] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step256928 : Forces 13 101 13 [1,2,0,7,9,5,8,12,11,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256929 : Forces 13 101 13 [1,2,0,7,9,5,8,0,11,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169336 : Forces 13 101 12 [1,2,0,7,9,5,8,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step256926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256928⟩, True.intro⟩, step256929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169337 : Forces 13 101 12 [1,2,0,7,9,5,8,0,0,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103760 : Forces 13 101 11 [1,2,0,7,9,5,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169335⟩, step169336⟩, step169337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52748 : Forces 13 101 10 [1,2,0,7,9,5,8,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103760
  decide +kernel

theorem step169338 : Forces 13 101 12 [1,2,0,7,0,5,8,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169339 : Forces 13 101 12 [1,2,11,7,0,5,8,9,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step256930 : Forces 13 101 13 [1,2,0,7,11,5,8,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256931 : Forces 13 101 13 [1,2,12,7,11,5,8,9,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step256932 : Forces 13 101 13 [1,2,0,7,11,5,8,9,12,0,6,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step256933 : Forces 13 101 13 [1,2,0,7,11,5,8,9,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169340 : Forces 13 101 12 [1,2,0,7,11,5,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step256930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256932⟩, step256933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256934 : Forces 13 101 13 [1,2,0,7,0,5,8,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256935 : Forces 13 101 13 [1,2,12,7,0,5,8,9,11,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step256936 : Forces 13 101 13 [1,2,0,7,12,5,8,9,11,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step256937 : Forces 13 101 13 [1,2,0,7,0,5,8,9,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169341 : Forces 13 101 12 [1,2,0,7,0,5,8,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step256934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256935⟩, True.intro⟩, step256936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169342 : Forces 13 101 12 [1,2,0,7,0,5,8,9,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103761 : Forces 13 101 11 [1,2,0,7,0,5,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169339⟩, True.intro⟩, step169340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169341⟩, step169342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52749 : Forces 13 101 10 [1,2,0,7,0,5,8,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103761
  decide +kernel

theorem step169343 : Forces 13 101 12 [1,2,0,7,0,5,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169344 : Forces 13 101 12 [1,2,11,7,0,5,8,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step256938 : Forces 13 101 13 [1,2,0,7,11,5,8,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256939 : Forces 13 101 13 [1,2,12,7,11,5,8,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step404599 : Forces 13 101 15 [1,2,0,7,11,5,8,12,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404600 : Forces 13 101 15 [1,2,14,7,11,5,8,12,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step404601 : Forces 13 101 15 [1,2,0,7,11,5,8,12,9,14,6,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step350452 : Forces 13 101 14 [1,2,0,7,11,5,8,12,9,0,6,4] [] Required := by
  refine splitGap ?_ step404599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256940 : Forces 13 101 13 [1,2,0,7,11,5,8,12,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step350452
  decide +kernel

theorem step256941 : Forces 13 101 13 [1,2,0,7,11,5,8,0,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169345 : Forces 13 101 12 [1,2,0,7,11,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256940⟩, True.intro⟩, step256941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256942 : Forces 13 101 13 [1,2,0,7,0,5,8,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256943 : Forces 13 101 13 [1,2,12,7,0,5,8,11,9,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step256944 : Forces 13 101 13 [1,2,0,7,12,5,8,11,9,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step256945 : Forces 13 101 13 [1,2,0,7,0,5,8,11,9,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169346 : Forces 13 101 12 [1,2,0,7,0,5,8,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step256942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256943⟩, True.intro⟩, step256944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256946 : Forces 13 101 13 [1,2,0,7,0,5,8,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256947 : Forces 13 101 13 [1,2,12,7,0,5,8,0,9,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step256948 : Forces 13 101 13 [1,2,0,7,12,5,8,0,9,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256949 : Forces 13 101 13 [1,2,0,7,0,5,8,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169347 : Forces 13 101 12 [1,2,0,7,0,5,8,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step256946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256947⟩, True.intro⟩, step256948⟩, True.intro⟩, True.intro⟩, step256949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103762 : Forces 13 101 11 [1,2,0,7,0,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169344⟩, True.intro⟩, step169345⟩, True.intro⟩, True.intro⟩, step169346⟩, True.intro⟩, step169347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52750 : Forces 13 101 10 [1,2,0,7,0,5,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103762
  decide +kernel

theorem step169348 : Forces 13 101 12 [1,2,0,7,0,5,8,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step169349 : Forces 13 101 12 [1,2,11,7,0,5,8,0,0,9,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step256950 : Forces 13 101 13 [1,2,0,7,11,5,8,0,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256951 : Forces 13 101 13 [1,2,12,7,11,5,8,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404602 : Forces 13 101 15 [1,2,0,7,11,5,8,12,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404603 : Forces 13 101 15 [1,2,14,7,11,5,8,12,0,9,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step404604 : Forces 13 101 15 [1,2,0,7,11,5,8,12,14,9,6,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step350453 : Forces 13 101 14 [1,2,0,7,11,5,8,12,0,9,6,4] [] Required := by
  refine splitGap ?_ step404602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256952 : Forces 13 101 13 [1,2,0,7,11,5,8,12,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step350453
  decide +kernel

theorem step256953 : Forces 13 101 13 [1,2,0,7,11,5,8,0,12,9,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step169350 : Forces 13 101 12 [1,2,0,7,11,5,8,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step256950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256952⟩, step256953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169351 : Forces 13 101 12 [1,2,0,7,0,5,8,11,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step256954 : Forces 13 101 13 [1,2,0,7,0,5,8,0,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256955 : Forces 13 101 13 [1,2,12,7,0,5,8,0,11,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step256956 : Forces 13 101 13 [1,2,0,7,12,5,8,0,11,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step256957 : Forces 13 101 13 [1,2,0,7,0,5,8,12,11,9,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step169352 : Forces 13 101 12 [1,2,0,7,0,5,8,0,11,9,6,4] [] Required := by
  refine splitGap ?_ step256954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256955⟩, True.intro⟩, step256956⟩, True.intro⟩, True.intro⟩, step256957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103763 : Forces 13 101 11 [1,2,0,7,0,5,8,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step169348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169349⟩, True.intro⟩, step169350⟩, True.intro⟩, True.intro⟩, step169351⟩, step169352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52751 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103763
  decide +kernel

theorem step23617 : Forces 13 101 9 [1,2,0,7,0,5,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52747⟩, True.intro⟩, step52748⟩, True.intro⟩, True.intro⟩, step52749⟩, step52750⟩, step52751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52752 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52753 : Forces 13 101 10 [1,2,9,7,0,5,0,8,0,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step52754 : Forces 13 101 10 [1,2,0,7,9,5,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step169353 : Forces 13 101 12 [1,2,0,7,0,5,9,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step169354 : Forces 13 101 12 [1,2,11,7,0,5,9,8,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step256958 : Forces 13 101 13 [1,2,0,7,11,5,9,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256959 : Forces 13 101 13 [1,2,12,7,11,5,9,8,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step256960 : Forces 13 101 13 [1,2,0,7,11,5,9,8,12,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256961 : Forces 13 101 13 [1,2,0,7,11,5,9,8,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169355 : Forces 13 101 12 [1,2,0,7,11,5,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step256958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256960⟩, step256961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256962 : Forces 13 101 13 [1,2,0,7,0,5,9,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256963 : Forces 13 101 13 [1,2,12,7,0,5,9,8,11,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step256964 : Forces 13 101 13 [1,2,0,7,12,5,9,8,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step256965 : Forces 13 101 13 [1,2,0,7,0,5,9,8,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169356 : Forces 13 101 12 [1,2,0,7,0,5,9,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step256962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256963⟩, True.intro⟩, step256964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169357 : Forces 13 101 12 [1,2,0,7,0,5,9,8,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103764 : Forces 13 101 11 [1,2,0,7,0,5,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169354⟩, True.intro⟩, step169355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169356⟩, step169357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52755 : Forces 13 101 10 [1,2,0,7,0,5,9,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103764
  decide +kernel

theorem step169358 : Forces 13 101 12 [1,2,0,7,0,5,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169359 : Forces 13 101 12 [1,2,11,7,0,5,0,8,9,0,6,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step256966 : Forces 13 101 13 [1,2,0,7,11,5,0,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256967 : Forces 13 101 13 [1,2,12,7,11,5,0,8,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step256968 : Forces 13 101 13 [1,2,0,7,11,5,12,8,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step256969 : Forces 13 101 13 [1,2,0,7,11,5,0,8,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169360 : Forces 13 101 12 [1,2,0,7,11,5,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256968⟩, True.intro⟩, True.intro⟩, step256969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256970 : Forces 13 101 13 [1,2,0,7,0,5,11,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256971 : Forces 13 101 13 [1,2,12,7,0,5,11,8,9,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step256972 : Forces 13 101 13 [1,2,0,7,12,5,11,8,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step256973 : Forces 13 101 13 [1,2,0,7,0,5,11,8,9,12,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169361 : Forces 13 101 12 [1,2,0,7,0,5,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256971⟩, True.intro⟩, step256972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169362 : Forces 13 101 12 [1,2,0,7,0,5,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103765 : Forces 13 101 11 [1,2,0,7,0,5,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step169358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169359⟩, True.intro⟩, step169360⟩, True.intro⟩, step169361⟩, True.intro⟩, True.intro⟩, step169362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52756 : Forces 13 101 10 [1,2,0,7,0,5,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103765
  decide +kernel

theorem step169363 : Forces 13 101 12 [1,2,0,7,0,5,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169364 : Forces 13 101 12 [1,2,11,7,0,5,0,8,0,9,6,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step256974 : Forces 13 101 13 [1,2,0,7,11,5,0,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256975 : Forces 13 101 13 [1,2,12,7,11,5,0,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step350454 : Forces 13 101 14 [1,2,0,7,11,5,12,8,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350455 : Forces 13 101 14 [1,2,13,7,11,5,12,8,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350456 : Forces 13 101 14 [1,2,0,7,11,5,12,8,13,9,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step256976 : Forces 13 101 13 [1,2,0,7,11,5,12,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step350454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350457 : Forces 13 101 14 [1,2,0,7,11,5,0,8,12,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350458 : Forces 13 101 14 [1,2,13,7,11,5,0,8,12,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350459 : Forces 13 101 14 [1,2,0,7,11,5,13,8,12,9,6,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step256977 : Forces 13 101 13 [1,2,0,7,11,5,0,8,12,9,6,4] [] Required := by
  refine splitGap ?_ step350457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169365 : Forces 13 101 12 [1,2,0,7,11,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step256974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256976⟩, True.intro⟩, step256977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169366 : Forces 13 101 12 [1,2,0,7,0,5,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169367 : Forces 13 101 12 [1,2,0,7,0,5,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103766 : Forces 13 101 11 [1,2,0,7,0,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step169363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169364⟩, True.intro⟩, step169365⟩, True.intro⟩, step169366⟩, True.intro⟩, step169367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52757 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103766
  decide +kernel

theorem step23618 : Forces 13 101 9 [1,2,0,7,0,5,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step52752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52753⟩, True.intro⟩, step52754⟩, True.intro⟩, step52755⟩, True.intro⟩, step52756⟩, step52757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52758 : Forces 13 101 10 [1,2,0,7,0,5,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52759 : Forces 13 101 10 [1,2,9,7,0,5,0,0,8,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step169368 : Forces 13 101 12 [1,2,0,7,9,5,0,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169369 : Forces 13 101 12 [1,2,11,7,9,5,0,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step169370 : Forces 13 101 12 [1,2,0,7,9,5,11,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256978 : Forces 13 101 13 [1,2,0,7,9,5,0,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256979 : Forces 13 101 13 [1,2,12,7,9,5,0,11,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step256980 : Forces 13 101 13 [1,2,0,7,9,5,12,11,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step350460 : Forces 13 101 14 [1,2,0,7,9,5,0,11,8,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350461 : Forces 13 101 14 [1,2,13,7,9,5,0,11,8,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350462 : Forces 13 101 14 [1,2,0,7,9,5,13,11,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step256981 : Forces 13 101 13 [1,2,0,7,9,5,0,11,8,12,6,4] [] Required := by
  refine splitGap ?_ step350460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169371 : Forces 13 101 12 [1,2,0,7,9,5,0,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256980⟩, True.intro⟩, True.intro⟩, step256981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169372 : Forces 13 101 12 [1,2,0,7,9,5,0,0,8,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103767 : Forces 13 101 11 [1,2,0,7,9,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169370⟩, step169371⟩, True.intro⟩, step169372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52760 : Forces 13 101 10 [1,2,0,7,9,5,0,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103767
  decide +kernel

theorem step169373 : Forces 13 101 12 [1,2,0,7,0,5,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169374 : Forces 13 101 12 [1,2,11,7,0,5,9,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step256982 : Forces 13 101 13 [1,2,0,7,11,5,9,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256983 : Forces 13 101 13 [1,2,12,7,11,5,9,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step350463 : Forces 13 101 14 [1,2,0,7,11,5,9,12,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350464 : Forces 13 101 14 [1,2,13,7,11,5,9,12,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step350465 : Forces 13 101 14 [1,2,0,7,11,5,9,12,8,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step256984 : Forces 13 101 13 [1,2,0,7,11,5,9,12,8,0,6,4] [] Required := by
  refine splitGap ?_ step350463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256985 : Forces 13 101 13 [1,2,0,7,11,5,9,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169375 : Forces 13 101 12 [1,2,0,7,11,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step256982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256984⟩, True.intro⟩, step256985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256986 : Forces 13 101 13 [1,2,0,7,0,5,9,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256987 : Forces 13 101 13 [1,2,12,7,0,5,9,11,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step256988 : Forces 13 101 13 [1,2,0,7,12,5,9,11,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step256989 : Forces 13 101 13 [1,2,0,7,0,5,9,11,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step169376 : Forces 13 101 12 [1,2,0,7,0,5,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256987⟩, True.intro⟩, step256988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256990 : Forces 13 101 13 [1,2,0,7,0,5,9,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256991 : Forces 13 101 13 [1,2,12,7,0,5,9,0,8,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step256992 : Forces 13 101 13 [1,2,0,7,12,5,9,0,8,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256993 : Forces 13 101 13 [1,2,0,7,0,5,9,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169377 : Forces 13 101 12 [1,2,0,7,0,5,9,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step256990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256991⟩, True.intro⟩, step256992⟩, True.intro⟩, True.intro⟩, step256993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103768 : Forces 13 101 11 [1,2,0,7,0,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169374⟩, True.intro⟩, step169375⟩, True.intro⟩, True.intro⟩, step169376⟩, True.intro⟩, step169377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52761 : Forces 13 101 10 [1,2,0,7,0,5,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103768
  decide +kernel

theorem step169378 : Forces 13 101 12 [1,2,0,7,0,5,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169379 : Forces 13 101 12 [1,2,11,7,0,5,0,9,8,0,6,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step256994 : Forces 13 101 13 [1,2,0,7,11,5,0,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256995 : Forces 13 101 13 [1,2,12,7,11,5,0,9,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step256996 : Forces 13 101 13 [1,2,0,7,11,5,12,9,8,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step256997 : Forces 13 101 13 [1,2,0,7,11,5,0,9,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169380 : Forces 13 101 12 [1,2,0,7,11,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256996⟩, True.intro⟩, True.intro⟩, step256997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256998 : Forces 13 101 13 [1,2,0,7,0,5,11,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256999 : Forces 13 101 13 [1,2,12,7,0,5,11,9,8,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step257000 : Forces 13 101 13 [1,2,0,7,12,5,11,9,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step257001 : Forces 13 101 13 [1,2,0,7,0,5,11,9,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step169381 : Forces 13 101 12 [1,2,0,7,0,5,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256999⟩, True.intro⟩, step257000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169382 : Forces 13 101 12 [1,2,0,7,0,5,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103769 : Forces 13 101 11 [1,2,0,7,0,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169379⟩, True.intro⟩, step169380⟩, True.intro⟩, step169381⟩, True.intro⟩, True.intro⟩, step169382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52762 : Forces 13 101 10 [1,2,0,7,0,5,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103769
  decide +kernel

theorem step169383 : Forces 13 101 12 [1,2,0,7,0,5,0,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169384 : Forces 13 101 12 [1,2,11,7,0,5,0,0,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x3299273111ca40a51852882942),(1,p 0x4d320e61e3148),(1,p 0x4d11ce61a2948)] ?_
  decide +kernel

theorem step169385 : Forces 13 101 12 [1,2,0,7,11,5,0,0,8,9,6,4] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step257002 : Forces 13 101 13 [1,2,0,7,0,5,11,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257003 : Forces 13 101 13 [1,2,12,7,0,5,11,0,8,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step257004 : Forces 13 101 13 [1,2,0,7,12,5,11,0,8,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step257005 : Forces 13 101 13 [1,2,0,7,0,5,11,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step169386 : Forces 13 101 12 [1,2,0,7,0,5,11,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step257002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257003⟩, True.intro⟩, step257004⟩, True.intro⟩, True.intro⟩, step257005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169387 : Forces 13 101 12 [1,2,0,7,0,5,0,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103770 : Forces 13 101 11 [1,2,0,7,0,5,0,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169384⟩, True.intro⟩, step169385⟩, True.intro⟩, step169386⟩, step169387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52763 : Forces 13 101 10 [1,2,0,7,0,5,0,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103770
  decide +kernel

theorem step23619 : Forces 13 101 9 [1,2,0,7,0,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step52758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52759⟩, True.intro⟩, step52760⟩, True.intro⟩, step52761⟩, step52762⟩, True.intro⟩, step52763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52764 : Forces 13 101 10 [1,2,0,7,0,5,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52765 : Forces 13 101 10 [1,2,9,7,0,5,0,0,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step52766 : Forces 13 101 10 [1,2,0,7,9,5,0,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step52767 : Forces 13 101 10 [1,2,0,7,0,5,9,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step169388 : Forces 13 101 12 [1,2,0,7,0,5,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169389 : Forces 13 101 12 [1,2,11,7,0,5,0,9,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169390 : Forces 13 101 12 [1,2,0,7,11,5,0,9,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step257006 : Forces 13 101 13 [1,2,0,7,0,5,11,9,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257007 : Forces 13 101 13 [1,2,12,7,0,5,11,9,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350466 : Forces 13 101 14 [1,2,0,7,12,5,11,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350467 : Forces 13 101 14 [1,2,13,7,12,5,11,9,0,8,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step432502 : Forces 13 101 16 [1,2,0,7,12,5,11,9,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step432503 : Forces 13 101 16 [1,2,15,7,12,5,11,9,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step404605 : Forces 13 101 15 [1,2,0,7,12,5,11,9,13,8,6,4] [] Required := by
  refine splitGap ?_ step432502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350468 : Forces 13 101 14 [1,2,0,7,12,5,11,9,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404605
  decide +kernel

theorem step257008 : Forces 13 101 13 [1,2,0,7,12,5,11,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step350466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257009 : Forces 13 101 13 [1,2,0,7,0,5,11,9,12,8,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step169391 : Forces 13 101 12 [1,2,0,7,0,5,11,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step257006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257007⟩, True.intro⟩, step257008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257010 : Forces 13 101 13 [1,2,0,7,0,5,0,9,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257011 : Forces 13 101 13 [1,2,12,7,0,5,0,9,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step257012 : Forces 13 101 13 [1,2,0,7,12,5,0,9,11,8,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step350469 : Forces 13 101 14 [1,2,0,7,0,5,12,9,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350470 : Forces 13 101 14 [1,2,13,7,0,5,12,9,11,8,6,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step350471 : Forces 13 101 14 [1,2,0,7,13,5,12,9,11,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step257013 : Forces 13 101 13 [1,2,0,7,0,5,12,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step350469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350470⟩, True.intro⟩, step350471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169392 : Forces 13 101 12 [1,2,0,7,0,5,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step257010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257011⟩, True.intro⟩, step257012⟩, True.intro⟩, step257013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103771 : Forces 13 101 11 [1,2,0,7,0,5,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step169388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169389⟩, True.intro⟩, step169390⟩, True.intro⟩, step169391⟩, True.intro⟩, step169392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52768 : Forces 13 101 10 [1,2,0,7,0,5,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103771
  decide +kernel

theorem step169393 : Forces 13 101 12 [1,2,0,7,0,5,0,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169394 : Forces 13 101 12 [1,2,11,7,0,5,0,0,9,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169395 : Forces 13 101 12 [1,2,0,7,11,5,0,0,9,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step257014 : Forces 13 101 13 [1,2,0,7,0,5,11,0,9,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257015 : Forces 13 101 13 [1,2,12,7,0,5,11,0,9,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step257016 : Forces 13 101 13 [1,2,0,7,12,5,11,0,9,8,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step257017 : Forces 13 101 13 [1,2,0,7,0,5,11,12,9,8,6,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step169396 : Forces 13 101 12 [1,2,0,7,0,5,11,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step257014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257015⟩, True.intro⟩, step257016⟩, True.intro⟩, True.intro⟩, step257017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169397 : Forces 13 101 12 [1,2,0,7,0,5,0,11,9,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103772 : Forces 13 101 11 [1,2,0,7,0,5,0,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step169393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169394⟩, True.intro⟩, step169395⟩, True.intro⟩, step169396⟩, step169397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52769 : Forces 13 101 10 [1,2,0,7,0,5,0,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103772
  decide +kernel

theorem step23620 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step52764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52765⟩, True.intro⟩, step52766⟩, True.intro⟩, step52767⟩, step52768⟩, step52769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10823 : Forces 13 101 8 [1,2,0,7,0,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23615⟩, True.intro⟩, step23616⟩, True.intro⟩, step23617⟩, step23618⟩, step23619⟩, step23620⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
