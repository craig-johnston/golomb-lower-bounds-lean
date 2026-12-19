import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32316 : Forces 13 101 9 [1,3,0,0,0,5,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32317 : Forces 13 101 9 [1,3,8,0,0,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step125698 : Forces 13 101 11 [1,3,0,8,0,5,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step125699 : Forces 13 101 11 [1,3,10,8,0,5,6,0,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x32aa6420e21061e3148),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step289731 : Forces 13 101 13 [1,3,0,8,10,5,6,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step289732 : Forces 13 101 13 [1,3,12,8,10,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289733 : Forces 13 101 13 [1,3,0,8,10,5,6,12,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step369255 : Forces 13 101 14 [1,3,0,8,10,5,6,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369256 : Forces 13 101 14 [1,3,13,8,10,5,6,0,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step414255 : Forces 13 101 15 [1,3,0,8,10,5,6,13,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414256 : Forces 13 101 15 [1,3,14,8,10,5,6,13,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step414257 : Forces 13 101 15 [1,3,0,8,10,5,6,13,12,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step369257 : Forces 13 101 14 [1,3,0,8,10,5,6,13,12,0,7,2] [] Required := by
  refine splitGap ?_ step414255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414258 : Forces 13 101 15 [1,3,0,8,10,5,6,0,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414259 : Forces 13 101 15 [1,3,14,8,10,5,6,0,12,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step414260 : Forces 13 101 15 [1,3,0,8,10,5,6,14,12,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step369258 : Forces 13 101 14 [1,3,0,8,10,5,6,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step414258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289734 : Forces 13 101 13 [1,3,0,8,10,5,6,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step369255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369257⟩, True.intro⟩, step369258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289735 : Forces 13 101 13 [1,3,0,8,10,5,6,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step199677 : Forces 13 101 12 [1,3,0,8,10,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step289731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289733⟩, step289734⟩, step289735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125700 : Forces 13 101 11 [1,3,0,8,10,5,6,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199677
  decide +kernel

theorem step289736 : Forces 13 101 13 [1,3,0,8,0,5,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step289737 : Forces 13 101 13 [1,3,12,8,0,5,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step369259 : Forces 13 101 14 [1,3,0,8,12,5,6,10,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369260 : Forces 13 101 14 [1,3,13,8,12,5,6,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step369261 : Forces 13 101 14 [1,3,0,8,12,5,6,10,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step369262 : Forces 13 101 14 [1,3,0,8,12,5,6,10,0,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step289738 : Forces 13 101 13 [1,3,0,8,12,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step369259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369261⟩, step369262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369263 : Forces 13 101 14 [1,3,0,8,0,5,6,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369264 : Forces 13 101 14 [1,3,13,8,0,5,6,10,12,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step369265 : Forces 13 101 14 [1,3,0,8,13,5,6,10,12,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step369266 : Forces 13 101 14 [1,3,0,8,0,5,6,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step289739 : Forces 13 101 13 [1,3,0,8,0,5,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step369263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369264⟩, True.intro⟩, step369265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289740 : Forces 13 101 13 [1,3,0,8,0,5,6,10,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199678 : Forces 13 101 12 [1,3,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step289736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289737⟩, True.intro⟩, step289738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289739⟩, step289740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125701 : Forces 13 101 11 [1,3,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199678
  decide +kernel

theorem step289741 : Forces 13 101 13 [1,3,0,8,0,5,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369267 : Forces 13 101 14 [1,3,12,8,0,5,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369268 : Forces 13 101 14 [1,3,12,8,13,5,6,0,10,0,7,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step369269 : Forces 13 101 14 [1,3,12,8,0,5,6,13,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step369270 : Forces 13 101 14 [1,3,12,8,0,5,6,0,10,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step289742 : Forces 13 101 13 [1,3,12,8,0,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step369267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369268⟩, True.intro⟩, True.intro⟩, step369269⟩, True.intro⟩, step369270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369271 : Forces 13 101 14 [1,3,0,8,12,5,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369272 : Forces 13 101 14 [1,3,13,8,12,5,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step369273 : Forces 13 101 14 [1,3,0,8,12,5,6,13,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step369274 : Forces 13 101 14 [1,3,0,8,12,5,6,0,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step289743 : Forces 13 101 13 [1,3,0,8,12,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step369271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369273⟩, True.intro⟩, step369274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369275 : Forces 13 101 14 [1,3,0,8,0,5,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414261 : Forces 13 101 15 [1,3,13,8,0,5,6,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step414262 : Forces 13 101 15 [1,3,13,8,14,5,6,12,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step414263 : Forces 13 101 15 [1,3,13,8,0,5,6,12,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369276 : Forces 13 101 14 [1,3,13,8,0,5,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step414261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369277 : Forces 13 101 14 [1,3,0,8,13,5,6,12,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369278 : Forces 13 101 14 [1,3,0,8,0,5,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step289744 : Forces 13 101 13 [1,3,0,8,0,5,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step369275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369276⟩, True.intro⟩, step369277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369279 : Forces 13 101 14 [1,3,0,8,0,5,6,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369280 : Forces 13 101 14 [1,3,13,8,0,5,6,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step369281 : Forces 13 101 14 [1,3,0,8,13,5,6,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step369282 : Forces 13 101 14 [1,3,0,8,0,5,6,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step289745 : Forces 13 101 13 [1,3,0,8,0,5,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step369279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369280⟩, True.intro⟩, step369281⟩, True.intro⟩, True.intro⟩, step369282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199679 : Forces 13 101 12 [1,3,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step289741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289742⟩, True.intro⟩, step289743⟩, True.intro⟩, True.intro⟩, step289744⟩, True.intro⟩, step289745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125702 : Forces 13 101 11 [1,3,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199679
  decide +kernel

theorem step289746 : Forces 13 101 13 [1,3,0,8,0,5,6,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step289747 : Forces 13 101 13 [1,3,12,8,0,5,6,0,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xaa2420e21061a2948)] ?_
  decide +kernel

theorem step289748 : Forces 13 101 13 [1,3,0,8,12,5,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step369283 : Forces 13 101 14 [1,3,0,8,0,5,6,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369284 : Forces 13 101 14 [1,3,13,8,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369285 : Forces 13 101 14 [1,3,0,8,13,5,6,12,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369286 : Forces 13 101 14 [1,3,0,8,0,5,6,12,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step289749 : Forces 13 101 13 [1,3,0,8,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step369283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369284⟩, True.intro⟩, step369285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369287 : Forces 13 101 14 [1,3,0,8,0,5,6,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369288 : Forces 13 101 14 [1,3,13,8,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414264 : Forces 13 101 15 [1,3,0,8,13,5,6,0,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414265 : Forces 13 101 15 [1,3,14,8,13,5,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414266 : Forces 13 101 15 [1,3,0,8,13,5,6,14,12,10,7,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step369289 : Forces 13 101 14 [1,3,0,8,13,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step414264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369290 : Forces 13 101 14 [1,3,0,8,0,5,6,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289750 : Forces 13 101 13 [1,3,0,8,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step369287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369288⟩, True.intro⟩, step369289⟩, True.intro⟩, True.intro⟩, step369290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199680 : Forces 13 101 12 [1,3,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step289746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289747⟩, True.intro⟩, step289748⟩, True.intro⟩, True.intro⟩, step289749⟩, step289750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125703 : Forces 13 101 11 [1,3,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step199680
  decide +kernel

theorem step68897 : Forces 13 101 10 [1,3,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125699⟩, True.intro⟩, step125700⟩, True.intro⟩, True.intro⟩, step125701⟩, step125702⟩, step125703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32318 : Forces 13 101 9 [1,3,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68897
  decide +kernel

theorem step125704 : Forces 13 101 11 [1,3,0,0,8,5,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step125705 : Forces 13 101 11 [1,3,10,0,8,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step289751 : Forces 13 101 13 [1,3,0,10,8,5,6,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step289752 : Forces 13 101 13 [1,3,12,10,8,5,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step289753 : Forces 13 101 13 [1,3,0,10,8,5,6,12,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step414267 : Forces 13 101 15 [1,3,0,10,8,5,6,0,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414268 : Forces 13 101 15 [1,3,14,10,8,5,6,0,12,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step436452 : Forces 13 101 16 [1,3,0,10,8,5,6,14,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436453 : Forces 13 101 16 [1,3,15,10,8,5,6,14,12,0,7,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step445936 : Forces 13 101 17 [1,3,0,10,8,5,6,14,12,15,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445937 : Forces 13 101 17 [1,3,16,10,8,5,6,14,12,15,7,2] [] Required := by
  refine collision 2 5 8 11 34 ?_
  decide +kernel

theorem step436454 : Forces 13 101 16 [1,3,0,10,8,5,6,14,12,15,7,2] [] Required := by
  refine splitGap ?_ step445936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414269 : Forces 13 101 15 [1,3,0,10,8,5,6,14,12,0,7,2] [] Required := by
  refine splitGap ?_ step436452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414270 : Forces 13 101 15 [1,3,0,10,8,5,6,0,12,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step369291 : Forces 13 101 14 [1,3,0,10,8,5,6,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step414267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414269⟩, True.intro⟩, step414270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289754 : Forces 13 101 13 [1,3,0,10,8,5,6,0,12,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369291
  decide +kernel

theorem step289755 : Forces 13 101 13 [1,3,0,10,8,5,6,0,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step199681 : Forces 13 101 12 [1,3,0,10,8,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step289751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289753⟩, step289754⟩, step289755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125706 : Forces 13 101 11 [1,3,0,10,8,5,6,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199681
  decide +kernel

theorem step125707 : Forces 13 101 11 [1,3,0,0,8,5,6,10,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step289756 : Forces 13 101 13 [1,3,0,0,8,5,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289757 : Forces 13 101 13 [1,3,12,0,8,5,6,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414271 : Forces 13 101 15 [1,3,0,12,8,5,6,0,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step436455 : Forces 13 101 16 [1,3,14,12,8,5,6,0,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436456 : Forces 13 101 16 [1,3,14,12,8,5,6,15,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step436457 : Forces 13 101 16 [1,3,14,12,8,5,6,0,10,15,7,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step414272 : Forces 13 101 15 [1,3,14,12,8,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step436455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436456⟩, True.intro⟩, step436457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414273 : Forces 13 101 15 [1,3,0,12,8,5,6,14,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step414274 : Forces 13 101 15 [1,3,0,12,8,5,6,0,10,14,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step369292 : Forces 13 101 14 [1,3,0,12,8,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step414271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414273⟩, True.intro⟩, step414274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289758 : Forces 13 101 13 [1,3,0,12,8,5,6,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369292
  decide +kernel

theorem step414275 : Forces 13 101 15 [1,3,0,0,8,5,6,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414276 : Forces 13 101 15 [1,3,14,0,8,5,6,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step414277 : Forces 13 101 15 [1,3,0,14,8,5,6,12,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step414278 : Forces 13 101 15 [1,3,0,0,8,5,6,12,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369293 : Forces 13 101 14 [1,3,0,0,8,5,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step414275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414276⟩, step414277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289759 : Forces 13 101 13 [1,3,0,0,8,5,6,12,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369293
  decide +kernel

theorem step289760 : Forces 13 101 13 [1,3,0,0,8,5,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step199682 : Forces 13 101 12 [1,3,0,0,8,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step289756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289757⟩, step289758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289759⟩, True.intro⟩, step289760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125708 : Forces 13 101 11 [1,3,0,0,8,5,6,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199682
  decide +kernel

theorem step125709 : Forces 13 101 11 [1,3,0,0,8,5,6,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68898 : Forces 13 101 10 [1,3,0,0,8,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step125704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125705⟩, step125706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125707⟩, step125708⟩, step125709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32319 : Forces 13 101 9 [1,3,0,0,8,5,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68898
  decide +kernel

theorem step125710 : Forces 13 101 11 [1,3,0,0,0,5,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step125711 : Forces 13 101 11 [1,3,10,0,0,5,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step289761 : Forces 13 101 13 [1,3,0,10,0,5,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step289762 : Forces 13 101 13 [1,3,12,10,0,5,6,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step369294 : Forces 13 101 14 [1,3,0,10,12,5,6,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369295 : Forces 13 101 14 [1,3,13,10,12,5,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step369296 : Forces 13 101 14 [1,3,0,10,12,5,6,8,13,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step369297 : Forces 13 101 14 [1,3,0,10,12,5,6,8,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step289763 : Forces 13 101 13 [1,3,0,10,12,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step369294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369296⟩, step369297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369298 : Forces 13 101 14 [1,3,0,10,0,5,6,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369299 : Forces 13 101 14 [1,3,13,10,0,5,6,8,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step436458 : Forces 13 101 16 [1,3,0,10,13,5,6,8,12,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436459 : Forces 13 101 16 [1,3,15,10,13,5,6,8,12,0,7,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step436460 : Forces 13 101 16 [1,3,0,10,13,5,6,8,12,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step414279 : Forces 13 101 15 [1,3,0,10,13,5,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step436458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369300 : Forces 13 101 14 [1,3,0,10,13,5,6,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step414279
  decide +kernel

theorem step369301 : Forces 13 101 14 [1,3,0,10,0,5,6,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289764 : Forces 13 101 13 [1,3,0,10,0,5,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step369298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369299⟩, True.intro⟩, step369300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289765 : Forces 13 101 13 [1,3,0,10,0,5,6,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step199683 : Forces 13 101 12 [1,3,0,10,0,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step289761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289762⟩, True.intro⟩, step289763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289764⟩, step289765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125712 : Forces 13 101 11 [1,3,0,10,0,5,6,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199683
  decide +kernel

theorem step289766 : Forces 13 101 13 [1,3,0,0,10,5,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step289767 : Forces 13 101 13 [1,3,12,0,10,5,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369302 : Forces 13 101 14 [1,3,0,12,10,5,6,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369303 : Forces 13 101 14 [1,3,13,12,10,5,6,8,0,0,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step369304 : Forces 13 101 14 [1,3,0,12,10,5,6,8,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step369305 : Forces 13 101 14 [1,3,0,12,10,5,6,8,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step289768 : Forces 13 101 13 [1,3,0,12,10,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step369302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369304⟩, step369305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369306 : Forces 13 101 14 [1,3,0,0,10,5,6,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369307 : Forces 13 101 14 [1,3,13,0,10,5,6,8,12,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step445938 : Forces 13 101 17 [1,3,0,13,10,5,6,8,12,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step445939 : Forces 13 101 17 [1,3,16,13,10,5,6,8,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step445940 : Forces 13 101 17 [1,3,0,13,10,5,6,8,12,16,7,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step436461 : Forces 13 101 16 [1,3,0,13,10,5,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step445938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414280 : Forces 13 101 15 [1,3,0,13,10,5,6,8,12,0,7,2] [] Required := by
  refine advance 4 6 ?_ step436461
  decide +kernel

theorem step369308 : Forces 13 101 14 [1,3,0,13,10,5,6,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step414280
  decide +kernel

theorem step369309 : Forces 13 101 14 [1,3,0,0,10,5,6,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289769 : Forces 13 101 13 [1,3,0,0,10,5,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step369306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369307⟩, step369308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289770 : Forces 13 101 13 [1,3,0,0,10,5,6,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step199684 : Forces 13 101 12 [1,3,0,0,10,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step289766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289767⟩, step289768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289769⟩, step289770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125713 : Forces 13 101 11 [1,3,0,0,10,5,6,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199684
  decide +kernel

theorem step289771 : Forces 13 101 13 [1,3,0,0,0,5,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step289772 : Forces 13 101 13 [1,3,12,0,0,5,6,8,10,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x1929491e58841842082102),(1666,p 0x294a1a2108)] ?_
  decide +kernel

theorem step369310 : Forces 13 101 14 [1,3,0,12,0,5,6,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369311 : Forces 13 101 14 [1,3,13,12,0,5,6,8,10,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step369312 : Forces 13 101 14 [1,3,0,12,13,5,6,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step369313 : Forces 13 101 14 [1,3,0,12,0,5,6,8,10,13,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step289773 : Forces 13 101 13 [1,3,0,12,0,5,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step369310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369311⟩, True.intro⟩, step369312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369314 : Forces 13 101 14 [1,3,0,0,12,5,6,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369315 : Forces 13 101 14 [1,3,13,0,12,5,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step436462 : Forces 13 101 16 [1,3,0,13,12,5,6,8,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436463 : Forces 13 101 16 [1,3,15,13,12,5,6,8,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step436464 : Forces 13 101 16 [1,3,0,13,12,5,6,8,10,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step414281 : Forces 13 101 15 [1,3,0,13,12,5,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step436462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369316 : Forces 13 101 14 [1,3,0,13,12,5,6,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step414281
  decide +kernel

theorem step369317 : Forces 13 101 14 [1,3,0,0,12,5,6,8,10,13,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step289774 : Forces 13 101 13 [1,3,0,0,12,5,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step369314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369315⟩, step369316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289775 : Forces 13 101 13 [1,3,0,0,0,5,6,8,10,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step199685 : Forces 13 101 12 [1,3,0,0,0,5,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step289771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289772⟩, step289773⟩, step289774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125714 : Forces 13 101 11 [1,3,0,0,0,5,6,8,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199685
  decide +kernel

theorem step125715 : Forces 13 101 11 [1,3,0,0,0,5,6,8,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step68899 : Forces 13 101 10 [1,3,0,0,0,5,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step125710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125711⟩, step125712⟩, step125713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125714⟩, step125715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32320 : Forces 13 101 9 [1,3,0,0,0,5,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68899
  decide +kernel

theorem step125716 : Forces 13 101 11 [1,3,0,0,0,5,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step125717 : Forces 13 101 11 [1,3,10,0,0,5,6,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step289776 : Forces 13 101 13 [1,3,0,10,0,5,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369318 : Forces 13 101 14 [1,3,12,10,0,5,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step414282 : Forces 13 101 15 [1,3,12,10,13,5,6,0,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414283 : Forces 13 101 15 [1,3,12,10,13,5,6,14,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step414284 : Forces 13 101 15 [1,3,12,10,13,5,6,0,8,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step369319 : Forces 13 101 14 [1,3,12,10,13,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step414282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414283⟩, True.intro⟩, step414284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414285 : Forces 13 101 15 [1,3,12,10,0,5,6,13,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step414286 : Forces 13 101 15 [1,3,12,10,14,5,6,13,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step414287 : Forces 13 101 15 [1,3,12,10,0,5,6,13,8,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step369320 : Forces 13 101 14 [1,3,12,10,0,5,6,13,8,0,7,2] [] Required := by
  refine splitGap ?_ step414285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369321 : Forces 13 101 14 [1,3,12,10,0,5,6,0,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step289777 : Forces 13 101 13 [1,3,12,10,0,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step369318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369319⟩, True.intro⟩, True.intro⟩, step369320⟩, True.intro⟩, step369321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369322 : Forces 13 101 14 [1,3,0,10,12,5,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369323 : Forces 13 101 14 [1,3,13,10,12,5,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step369324 : Forces 13 101 14 [1,3,0,10,12,5,6,13,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step369325 : Forces 13 101 14 [1,3,0,10,12,5,6,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step289778 : Forces 13 101 13 [1,3,0,10,12,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step369322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369324⟩, True.intro⟩, step369325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369326 : Forces 13 101 14 [1,3,0,10,0,5,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369327 : Forces 13 101 14 [1,3,13,10,0,5,6,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step369328 : Forces 13 101 14 [1,3,0,10,13,5,6,12,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369329 : Forces 13 101 14 [1,3,0,10,0,5,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289779 : Forces 13 101 13 [1,3,0,10,0,5,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step369326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369327⟩, True.intro⟩, step369328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369330 : Forces 13 101 14 [1,3,0,10,0,5,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369331 : Forces 13 101 14 [1,3,13,10,0,5,6,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step414288 : Forces 13 101 15 [1,3,0,10,13,5,6,0,8,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414289 : Forces 13 101 15 [1,3,14,10,13,5,6,0,8,12,7,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step414290 : Forces 13 101 15 [1,3,0,10,13,5,6,14,8,12,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step369332 : Forces 13 101 14 [1,3,0,10,13,5,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step414288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369333 : Forces 13 101 14 [1,3,0,10,0,5,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step289780 : Forces 13 101 13 [1,3,0,10,0,5,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step369330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369331⟩, True.intro⟩, step369332⟩, True.intro⟩, True.intro⟩, step369333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199686 : Forces 13 101 12 [1,3,0,10,0,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step289776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289777⟩, True.intro⟩, step289778⟩, True.intro⟩, True.intro⟩, step289779⟩, True.intro⟩, step289780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125718 : Forces 13 101 11 [1,3,0,10,0,5,6,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199686
  decide +kernel

theorem step289781 : Forces 13 101 13 [1,3,0,0,10,5,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289782 : Forces 13 101 13 [1,3,12,0,10,5,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369334 : Forces 13 101 14 [1,3,0,12,10,5,6,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414291 : Forces 13 101 15 [1,3,13,12,10,5,6,0,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step414292 : Forces 13 101 15 [1,3,13,12,10,5,6,14,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step414293 : Forces 13 101 15 [1,3,13,12,10,5,6,0,8,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step369335 : Forces 13 101 14 [1,3,13,12,10,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step414291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414292⟩, True.intro⟩, step414293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369336 : Forces 13 101 14 [1,3,0,12,10,5,6,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step369337 : Forces 13 101 14 [1,3,0,12,10,5,6,0,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step289783 : Forces 13 101 13 [1,3,0,12,10,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step369334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369336⟩, True.intro⟩, step369337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369338 : Forces 13 101 14 [1,3,0,0,10,5,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414294 : Forces 13 101 15 [1,3,13,0,10,5,6,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step414295 : Forces 13 101 15 [1,3,13,14,10,5,6,12,8,0,7,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step414296 : Forces 13 101 15 [1,3,13,0,10,5,6,12,8,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369339 : Forces 13 101 14 [1,3,13,0,10,5,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step414294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369340 : Forces 13 101 14 [1,3,0,13,10,5,6,12,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step369341 : Forces 13 101 14 [1,3,0,0,10,5,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289784 : Forces 13 101 13 [1,3,0,0,10,5,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step369338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369339⟩, step369340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289785 : Forces 13 101 13 [1,3,0,0,10,5,6,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step199687 : Forces 13 101 12 [1,3,0,0,10,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step289781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289782⟩, step289783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289784⟩, True.intro⟩, step289785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125719 : Forces 13 101 11 [1,3,0,0,10,5,6,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199687
  decide +kernel

theorem step289786 : Forces 13 101 13 [1,3,0,0,0,5,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step289787 : Forces 13 101 13 [1,3,12,0,0,5,6,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step369342 : Forces 13 101 14 [1,3,0,12,0,5,6,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369343 : Forces 13 101 14 [1,3,13,12,0,5,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step369344 : Forces 13 101 14 [1,3,0,12,13,5,6,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step369345 : Forces 13 101 14 [1,3,0,12,0,5,6,10,8,13,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step289788 : Forces 13 101 13 [1,3,0,12,0,5,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step369342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369343⟩, True.intro⟩, step369344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369346 : Forces 13 101 14 [1,3,0,0,12,5,6,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369347 : Forces 13 101 14 [1,3,13,0,12,5,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step414297 : Forces 13 101 15 [1,3,0,13,12,5,6,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414298 : Forces 13 101 15 [1,3,14,13,12,5,6,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414299 : Forces 13 101 15 [1,3,0,13,12,5,6,10,8,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369348 : Forces 13 101 14 [1,3,0,13,12,5,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step414297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369349 : Forces 13 101 14 [1,3,0,0,12,5,6,10,8,13,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step289789 : Forces 13 101 13 [1,3,0,0,12,5,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step369346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369347⟩, step369348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289790 : Forces 13 101 13 [1,3,0,0,0,5,6,10,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199688 : Forces 13 101 12 [1,3,0,0,0,5,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step289786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289787⟩, step289788⟩, step289789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125720 : Forces 13 101 11 [1,3,0,0,0,5,6,10,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step199688
  decide +kernel

theorem step289791 : Forces 13 101 13 [1,3,0,0,0,5,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step289792 : Forces 13 101 13 [1,3,12,0,0,5,6,0,8,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step369350 : Forces 13 101 14 [1,3,0,12,0,5,6,0,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369351 : Forces 13 101 14 [1,3,13,12,0,5,6,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369352 : Forces 13 101 14 [1,3,0,12,13,5,6,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step369353 : Forces 13 101 14 [1,3,0,12,0,5,6,13,8,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289793 : Forces 13 101 13 [1,3,0,12,0,5,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step369350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369351⟩, True.intro⟩, step369352⟩, True.intro⟩, True.intro⟩, step369353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289794 : Forces 13 101 13 [1,3,0,0,12,5,6,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289795 : Forces 13 101 13 [1,3,0,0,0,5,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199689 : Forces 13 101 12 [1,3,0,0,0,5,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step289791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289792⟩, step289793⟩, step289794⟩, True.intro⟩, True.intro⟩, step289795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125721 : Forces 13 101 11 [1,3,0,0,0,5,6,0,8,10,7,2] [] Required := by
  refine advance 5 7 ?_ step199689
  decide +kernel

theorem step68900 : Forces 13 101 10 [1,3,0,0,0,5,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step125716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125717⟩, step125718⟩, step125719⟩, True.intro⟩, True.intro⟩, step125720⟩, True.intro⟩, step125721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32321 : Forces 13 101 9 [1,3,0,0,0,5,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68900
  decide +kernel

theorem step125722 : Forces 13 101 11 [1,3,0,0,0,5,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step125723 : Forces 13 101 11 [1,3,10,0,0,5,6,0,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0xaa6420e21061e58841842082102),(1,p 0x55321071a48841842082102),(1,p 0x1321081a2108),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step289796 : Forces 13 101 13 [1,3,0,10,0,5,6,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step289797 : Forces 13 101 13 [1,3,12,10,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289798 : Forces 13 101 13 [1,3,0,10,12,5,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step369354 : Forces 13 101 14 [1,3,0,10,0,5,6,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369355 : Forces 13 101 14 [1,3,13,10,0,5,6,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369356 : Forces 13 101 14 [1,3,0,10,13,5,6,12,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414300 : Forces 13 101 15 [1,3,0,10,0,5,6,12,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414301 : Forces 13 101 15 [1,3,14,10,0,5,6,12,13,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414302 : Forces 13 101 15 [1,3,0,10,14,5,6,12,13,8,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step369357 : Forces 13 101 14 [1,3,0,10,0,5,6,12,13,8,7,2] [] Required := by
  refine splitGap ?_ step414300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414301⟩, True.intro⟩, step414302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289799 : Forces 13 101 13 [1,3,0,10,0,5,6,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step369354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369355⟩, True.intro⟩, step369356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369358 : Forces 13 101 14 [1,3,0,10,0,5,6,0,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369359 : Forces 13 101 14 [1,3,13,10,0,5,6,0,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414303 : Forces 13 101 15 [1,3,0,10,13,5,6,0,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414304 : Forces 13 101 15 [1,3,14,10,13,5,6,0,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414305 : Forces 13 101 15 [1,3,0,10,13,5,6,14,12,8,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step369360 : Forces 13 101 14 [1,3,0,10,13,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step414303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414306 : Forces 13 101 15 [1,3,0,10,0,5,6,13,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414307 : Forces 13 101 15 [1,3,14,10,0,5,6,13,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414308 : Forces 13 101 15 [1,3,0,10,14,5,6,13,12,8,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step369361 : Forces 13 101 14 [1,3,0,10,0,5,6,13,12,8,7,2] [] Required := by
  refine splitGap ?_ step414306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414307⟩, True.intro⟩, step414308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289800 : Forces 13 101 13 [1,3,0,10,0,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step369358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369359⟩, True.intro⟩, step369360⟩, True.intro⟩, True.intro⟩, step369361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199690 : Forces 13 101 12 [1,3,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step289796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289797⟩, True.intro⟩, step289798⟩, True.intro⟩, True.intro⟩, step289799⟩, step289800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125724 : Forces 13 101 11 [1,3,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step199690
  decide +kernel

theorem step125725 : Forces 13 101 11 [1,3,0,0,10,5,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step289801 : Forces 13 101 13 [1,3,0,0,0,5,6,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step289802 : Forces 13 101 13 [1,3,12,0,0,5,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step369362 : Forces 13 101 14 [1,3,0,12,0,5,6,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369363 : Forces 13 101 14 [1,3,13,12,0,5,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step414309 : Forces 13 101 15 [1,3,0,12,13,5,6,10,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414310 : Forces 13 101 15 [1,3,14,12,13,5,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414311 : Forces 13 101 15 [1,3,0,12,13,5,6,10,14,8,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step369364 : Forces 13 101 14 [1,3,0,12,13,5,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step414309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369365 : Forces 13 101 14 [1,3,0,12,0,5,6,10,13,8,7,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step289803 : Forces 13 101 13 [1,3,0,12,0,5,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step369362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369363⟩, True.intro⟩, step369364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289804 : Forces 13 101 13 [1,3,0,0,12,5,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289805 : Forces 13 101 13 [1,3,0,0,0,5,6,10,12,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x3c91c318818c2)] ?_
  decide +kernel

theorem step199691 : Forces 13 101 12 [1,3,0,0,0,5,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step289801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289802⟩, step289803⟩, step289804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125726 : Forces 13 101 11 [1,3,0,0,0,5,6,10,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step199691
  decide +kernel

theorem step289806 : Forces 13 101 13 [1,3,0,0,0,5,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step289807 : Forces 13 101 13 [1,3,12,0,0,5,6,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step369366 : Forces 13 101 14 [1,3,0,12,0,5,6,0,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369367 : Forces 13 101 14 [1,3,13,12,0,5,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369368 : Forces 13 101 14 [1,3,0,12,13,5,6,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step414312 : Forces 13 101 15 [1,3,0,12,0,5,6,13,10,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414313 : Forces 13 101 15 [1,3,14,12,0,5,6,13,10,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414314 : Forces 13 101 15 [1,3,0,12,14,5,6,13,10,8,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369369 : Forces 13 101 14 [1,3,0,12,0,5,6,13,10,8,7,2] [] Required := by
  refine splitGap ?_ step414312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414313⟩, True.intro⟩, step414314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289808 : Forces 13 101 13 [1,3,0,12,0,5,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step369366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369367⟩, True.intro⟩, step369368⟩, True.intro⟩, True.intro⟩, step369369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289809 : Forces 13 101 13 [1,3,0,0,12,5,6,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289810 : Forces 13 101 13 [1,3,0,0,0,5,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199692 : Forces 13 101 12 [1,3,0,0,0,5,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step289806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289807⟩, step289808⟩, step289809⟩, True.intro⟩, True.intro⟩, step289810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125727 : Forces 13 101 11 [1,3,0,0,0,5,6,0,10,8,7,2] [] Required := by
  refine advance 5 7 ?_ step199692
  decide +kernel

theorem step68901 : Forces 13 101 10 [1,3,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step125722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125723⟩, step125724⟩, step125725⟩, True.intro⟩, True.intro⟩, step125726⟩, step125727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32322 : Forces 13 101 9 [1,3,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68901
  decide +kernel

theorem step14474 : Forces 13 101 8 [1,3,0,0,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step32316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32317⟩, step32318⟩, step32319⟩, True.intro⟩, True.intro⟩, step32320⟩, step32321⟩, step32322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14475 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
