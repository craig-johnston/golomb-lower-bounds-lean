import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22844 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22845 : Forces 13 101 9 [1,2,8,7,0,6,0,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step101660 : Forces 13 101 11 [1,2,0,7,8,6,0,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step101661 : Forces 13 101 11 [1,2,10,7,8,6,0,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step167074 : Forces 13 101 12 [1,2,0,7,8,6,10,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167075 : Forces 13 101 12 [1,2,11,7,8,6,10,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step167076 : Forces 13 101 12 [1,2,0,7,8,6,10,11,0,0,4,5] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step254220 : Forces 13 101 13 [1,2,0,7,8,6,10,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254221 : Forces 13 101 13 [1,2,12,7,8,6,10,0,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254222 : Forces 13 101 13 [1,2,0,7,8,6,10,12,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step254223 : Forces 13 101 13 [1,2,0,7,8,6,10,0,11,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step167077 : Forces 13 101 12 [1,2,0,7,8,6,10,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254222⟩, True.intro⟩, step254223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167078 : Forces 13 101 12 [1,2,0,7,8,6,10,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101662 : Forces 13 101 11 [1,2,0,7,8,6,10,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167076⟩, step167077⟩, step167078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101663 : Forces 13 101 11 [1,2,0,7,8,6,0,10,0,0,4,5] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step167079 : Forces 13 101 12 [1,2,0,7,8,6,0,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167080 : Forces 13 101 12 [1,2,11,7,8,6,0,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254224 : Forces 13 101 13 [1,2,0,7,8,6,11,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254225 : Forces 13 101 13 [1,2,12,7,8,6,11,0,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254226 : Forces 13 101 13 [1,2,0,7,8,6,11,12,10,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step254227 : Forces 13 101 13 [1,2,0,7,8,6,11,0,10,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step167081 : Forces 13 101 12 [1,2,0,7,8,6,11,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254226⟩, True.intro⟩, step254227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167082 : Forces 13 101 12 [1,2,0,7,8,6,0,11,10,0,4,5] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step167083 : Forces 13 101 12 [1,2,0,7,8,6,0,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101664 : Forces 13 101 11 [1,2,0,7,8,6,0,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167081⟩, step167082⟩, True.intro⟩, step167083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101665 : Forces 13 101 11 [1,2,0,7,8,6,0,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51275 : Forces 13 101 10 [1,2,0,7,8,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101662⟩, step101663⟩, step101664⟩, step101665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22846 : Forces 13 101 9 [1,2,0,7,8,6,0,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51275
  decide +kernel

theorem step101666 : Forces 13 101 11 [1,2,0,7,0,6,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101667 : Forces 13 101 11 [1,2,10,7,0,6,8,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c8420314a),(1,p 0x264210)] ?_
  decide +kernel

theorem step167084 : Forces 13 101 12 [1,2,0,7,10,6,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167085 : Forces 13 101 12 [1,2,11,7,10,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254228 : Forces 13 101 13 [1,2,0,7,10,6,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254229 : Forces 13 101 13 [1,2,12,7,10,6,8,11,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step254230 : Forces 13 101 13 [1,2,0,7,10,6,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step254231 : Forces 13 101 13 [1,2,0,7,10,6,8,11,0,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167086 : Forces 13 101 12 [1,2,0,7,10,6,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step254228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254230⟩, step254231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254232 : Forces 13 101 13 [1,2,0,7,10,6,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254233 : Forces 13 101 13 [1,2,12,7,10,6,8,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254234 : Forces 13 101 13 [1,2,0,7,10,6,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step254235 : Forces 13 101 13 [1,2,0,7,10,6,8,0,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167087 : Forces 13 101 12 [1,2,0,7,10,6,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254234⟩, True.intro⟩, step254235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254236 : Forces 13 101 13 [1,2,0,7,10,6,8,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step254237 : Forces 13 101 13 [1,2,12,7,10,6,8,0,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254238 : Forces 13 101 13 [1,2,0,7,10,6,8,12,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254239 : Forces 13 101 13 [1,2,0,7,10,6,8,0,12,11,4,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step167088 : Forces 13 101 12 [1,2,0,7,10,6,8,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step254236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254238⟩, step254239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101668 : Forces 13 101 11 [1,2,0,7,10,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167086⟩, step167087⟩, step167088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167089 : Forces 13 101 12 [1,2,0,7,0,6,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167090 : Forces 13 101 12 [1,2,11,7,0,6,8,10,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step167091 : Forces 13 101 12 [1,2,0,7,11,6,8,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254240 : Forces 13 101 13 [1,2,0,7,0,6,8,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254241 : Forces 13 101 13 [1,2,12,7,0,6,8,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254242 : Forces 13 101 13 [1,2,0,7,12,6,8,10,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254243 : Forces 13 101 13 [1,2,0,7,0,6,8,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167092 : Forces 13 101 12 [1,2,0,7,0,6,8,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254241⟩, True.intro⟩, step254242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254244 : Forces 13 101 13 [1,2,0,7,0,6,8,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254245 : Forces 13 101 13 [1,2,12,7,0,6,8,10,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254246 : Forces 13 101 13 [1,2,0,7,12,6,8,10,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step349673 : Forces 13 101 14 [1,2,0,7,0,6,8,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349674 : Forces 13 101 14 [1,2,13,7,0,6,8,10,12,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349675 : Forces 13 101 14 [1,2,0,7,13,6,8,10,12,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254247 : Forces 13 101 13 [1,2,0,7,0,6,8,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step349673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349674⟩, True.intro⟩, step349675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167093 : Forces 13 101 12 [1,2,0,7,0,6,8,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step254244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254245⟩, True.intro⟩, step254246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101669 : Forces 13 101 11 [1,2,0,7,0,6,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167090⟩, True.intro⟩, step167091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167092⟩, step167093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167094 : Forces 13 101 12 [1,2,0,7,0,6,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167095 : Forces 13 101 12 [1,2,11,7,0,6,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254248 : Forces 13 101 13 [1,2,0,7,11,6,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254249 : Forces 13 101 13 [1,2,12,7,11,6,8,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349676 : Forces 13 101 14 [1,2,0,7,11,6,8,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349677 : Forces 13 101 14 [1,2,13,7,11,6,8,12,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step349678 : Forces 13 101 14 [1,2,0,7,11,6,8,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254250 : Forces 13 101 13 [1,2,0,7,11,6,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step349676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349679 : Forces 13 101 14 [1,2,0,7,11,6,8,0,10,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step349680 : Forces 13 101 14 [1,2,13,7,11,6,8,0,10,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349681 : Forces 13 101 14 [1,2,0,7,11,6,8,13,10,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step254251 : Forces 13 101 13 [1,2,0,7,11,6,8,0,10,12,4,5] [] Required := by
  refine splitGap ?_ step349679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167096 : Forces 13 101 12 [1,2,0,7,11,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254250⟩, True.intro⟩, step254251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254252 : Forces 13 101 13 [1,2,0,7,0,6,8,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254253 : Forces 13 101 13 [1,2,12,7,0,6,8,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step254254 : Forces 13 101 13 [1,2,0,7,12,6,8,11,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step254255 : Forces 13 101 13 [1,2,0,7,0,6,8,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167097 : Forces 13 101 12 [1,2,0,7,0,6,8,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254253⟩, True.intro⟩, step254254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254256 : Forces 13 101 13 [1,2,0,7,0,6,8,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254257 : Forces 13 101 13 [1,2,12,7,0,6,8,0,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254258 : Forces 13 101 13 [1,2,0,7,12,6,8,0,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step254259 : Forces 13 101 13 [1,2,0,7,0,6,8,12,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step167098 : Forces 13 101 12 [1,2,0,7,0,6,8,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step254256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254257⟩, True.intro⟩, step254258⟩, True.intro⟩, True.intro⟩, step254259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101670 : Forces 13 101 11 [1,2,0,7,0,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167095⟩, True.intro⟩, step167096⟩, True.intro⟩, True.intro⟩, step167097⟩, True.intro⟩, step167098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101671 : Forces 13 101 11 [1,2,0,7,0,6,8,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51276 : Forces 13 101 10 [1,2,0,7,0,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101667⟩, True.intro⟩, step101668⟩, True.intro⟩, True.intro⟩, step101669⟩, step101670⟩, step101671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22847 : Forces 13 101 9 [1,2,0,7,0,6,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51276
  decide +kernel

theorem step101672 : Forces 13 101 11 [1,2,0,7,0,6,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101673 : Forces 13 101 11 [1,2,10,7,0,6,0,8,0,0,4,5] [] Required := by
  refine priced 10000 [(256,p 0x1964c4a0992730f1ca40c51862883142),(770,p 0x32c92941320e61e3148),(1025,p 0x3299294111ce61a2948),(770,p 0x4a52)] ?_
  decide +kernel

theorem step167099 : Forces 13 101 12 [1,2,0,7,10,6,0,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167100 : Forces 13 101 12 [1,2,11,7,10,6,0,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167101 : Forces 13 101 12 [1,2,0,7,10,6,11,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254260 : Forces 13 101 13 [1,2,0,7,10,6,0,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254261 : Forces 13 101 13 [1,2,12,7,10,6,0,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step349682 : Forces 13 101 14 [1,2,0,7,10,6,12,8,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349683 : Forces 13 101 14 [1,2,13,7,10,6,12,8,11,0,4,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step349684 : Forces 13 101 14 [1,2,0,7,10,6,12,8,11,13,4,5] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step254262 : Forces 13 101 13 [1,2,0,7,10,6,12,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step349682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254263 : Forces 13 101 13 [1,2,0,7,10,6,0,8,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167102 : Forces 13 101 12 [1,2,0,7,10,6,0,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254262⟩, True.intro⟩, True.intro⟩, step254263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254264 : Forces 13 101 13 [1,2,0,7,10,6,0,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254265 : Forces 13 101 13 [1,2,12,7,10,6,0,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254266 : Forces 13 101 13 [1,2,0,7,10,6,12,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254267 : Forces 13 101 13 [1,2,0,7,10,6,0,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167103 : Forces 13 101 12 [1,2,0,7,10,6,0,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254266⟩, True.intro⟩, step254267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101674 : Forces 13 101 11 [1,2,0,7,10,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167101⟩, True.intro⟩, step167102⟩, step167103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167104 : Forces 13 101 12 [1,2,0,7,0,6,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167105 : Forces 13 101 12 [1,2,11,7,0,6,10,8,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step167106 : Forces 13 101 12 [1,2,0,7,11,6,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254268 : Forces 13 101 13 [1,2,0,7,0,6,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254269 : Forces 13 101 13 [1,2,12,7,0,6,10,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step254270 : Forces 13 101 13 [1,2,0,7,12,6,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254271 : Forces 13 101 13 [1,2,0,7,0,6,10,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167107 : Forces 13 101 12 [1,2,0,7,0,6,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254269⟩, True.intro⟩, step254270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254272 : Forces 13 101 13 [1,2,0,7,0,6,10,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254273 : Forces 13 101 13 [1,2,12,7,0,6,10,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254274 : Forces 13 101 13 [1,2,0,7,12,6,10,8,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254275 : Forces 13 101 13 [1,2,0,7,0,6,10,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167108 : Forces 13 101 12 [1,2,0,7,0,6,10,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254273⟩, True.intro⟩, step254274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101675 : Forces 13 101 11 [1,2,0,7,0,6,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167105⟩, True.intro⟩, step167106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167107⟩, step167108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167109 : Forces 13 101 12 [1,2,0,7,0,6,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167110 : Forces 13 101 12 [1,2,11,7,0,6,0,8,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step167111 : Forces 13 101 12 [1,2,0,7,11,6,0,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254276 : Forces 13 101 13 [1,2,0,7,0,6,11,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254277 : Forces 13 101 13 [1,2,12,7,0,6,11,8,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step254278 : Forces 13 101 13 [1,2,0,7,12,6,11,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step349685 : Forces 13 101 14 [1,2,0,7,0,6,11,8,10,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349686 : Forces 13 101 14 [1,2,13,7,0,6,11,8,10,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349687 : Forces 13 101 14 [1,2,0,7,13,6,11,8,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step254279 : Forces 13 101 13 [1,2,0,7,0,6,11,8,10,12,4,5] [] Required := by
  refine splitGap ?_ step349685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349686⟩, True.intro⟩, step349687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167112 : Forces 13 101 12 [1,2,0,7,0,6,11,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254277⟩, True.intro⟩, step254278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254280 : Forces 13 101 13 [1,2,0,7,0,6,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step254281 : Forces 13 101 13 [1,2,12,7,0,6,0,8,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254282 : Forces 13 101 13 [1,2,0,7,12,6,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step254283 : Forces 13 101 13 [1,2,0,7,0,6,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step167113 : Forces 13 101 12 [1,2,0,7,0,6,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step254280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254281⟩, True.intro⟩, step254282⟩, True.intro⟩, step254283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101676 : Forces 13 101 11 [1,2,0,7,0,6,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167110⟩, True.intro⟩, step167111⟩, True.intro⟩, step167112⟩, True.intro⟩, True.intro⟩, step167113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167114 : Forces 13 101 12 [1,2,0,7,0,6,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167115 : Forces 13 101 12 [1,2,11,7,0,6,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254284 : Forces 13 101 13 [1,2,0,7,11,6,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254285 : Forces 13 101 13 [1,2,12,7,11,6,0,8,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step254286 : Forces 13 101 13 [1,2,0,7,11,6,12,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step349688 : Forces 13 101 14 [1,2,0,7,11,6,0,8,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349689 : Forces 13 101 14 [1,2,13,7,11,6,0,8,12,10,4,5] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step349690 : Forces 13 101 14 [1,2,0,7,11,6,13,8,12,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254287 : Forces 13 101 13 [1,2,0,7,11,6,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step349688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167116 : Forces 13 101 12 [1,2,0,7,11,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step254284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254286⟩, True.intro⟩, step254287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167117 : Forces 13 101 12 [1,2,0,7,0,6,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step167118 : Forces 13 101 12 [1,2,0,7,0,6,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101677 : Forces 13 101 11 [1,2,0,7,0,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step167114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167115⟩, True.intro⟩, step167116⟩, True.intro⟩, step167117⟩, True.intro⟩, step167118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51277 : Forces 13 101 10 [1,2,0,7,0,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101673⟩, True.intro⟩, step101674⟩, True.intro⟩, step101675⟩, True.intro⟩, step101676⟩, step101677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22848 : Forces 13 101 9 [1,2,0,7,0,6,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51277
  decide +kernel

theorem step101678 : Forces 13 101 11 [1,2,0,7,0,6,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101679 : Forces 13 101 11 [1,2,10,7,0,6,0,0,8,0,4,5] [] Required := by
  refine priced 9999 [(256,p 0x19314932992730f1ca40c51862883142),(770,p 0x3262924d320e61e3148),(1025,p 0x62944d11ce61a2948),(770,p 0x4210)] ?_
  decide +kernel

theorem step167119 : Forces 13 101 12 [1,2,0,7,10,6,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167120 : Forces 13 101 12 [1,2,11,7,10,6,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step167121 : Forces 13 101 12 [1,2,0,7,10,6,11,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254288 : Forces 13 101 13 [1,2,0,7,10,6,0,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254289 : Forces 13 101 13 [1,2,12,7,10,6,0,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step254290 : Forces 13 101 13 [1,2,0,7,10,6,12,11,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step254291 : Forces 13 101 13 [1,2,0,7,10,6,0,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167122 : Forces 13 101 12 [1,2,0,7,10,6,0,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254290⟩, True.intro⟩, True.intro⟩, step254291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167123 : Forces 13 101 12 [1,2,0,7,10,6,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step101680 : Forces 13 101 11 [1,2,0,7,10,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167121⟩, step167122⟩, True.intro⟩, step167123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167124 : Forces 13 101 12 [1,2,0,7,0,6,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167125 : Forces 13 101 12 [1,2,11,7,0,6,10,0,8,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step254292 : Forces 13 101 13 [1,2,0,7,11,6,10,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254293 : Forces 13 101 13 [1,2,12,7,11,6,10,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step349691 : Forces 13 101 14 [1,2,0,7,11,6,10,12,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349692 : Forces 13 101 14 [1,2,13,7,11,6,10,12,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step349693 : Forces 13 101 14 [1,2,0,7,11,6,10,12,8,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step254294 : Forces 13 101 13 [1,2,0,7,11,6,10,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step349691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254295 : Forces 13 101 13 [1,2,0,7,11,6,10,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167126 : Forces 13 101 12 [1,2,0,7,11,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254294⟩, True.intro⟩, step254295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254296 : Forces 13 101 13 [1,2,0,7,0,6,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254297 : Forces 13 101 13 [1,2,12,7,0,6,10,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step254298 : Forces 13 101 13 [1,2,0,7,12,6,10,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254299 : Forces 13 101 13 [1,2,0,7,0,6,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167127 : Forces 13 101 12 [1,2,0,7,0,6,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254297⟩, True.intro⟩, step254298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254300 : Forces 13 101 13 [1,2,0,7,0,6,10,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254301 : Forces 13 101 13 [1,2,12,7,0,6,10,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254302 : Forces 13 101 13 [1,2,0,7,12,6,10,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step254303 : Forces 13 101 13 [1,2,0,7,0,6,10,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167128 : Forces 13 101 12 [1,2,0,7,0,6,10,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254301⟩, True.intro⟩, step254302⟩, True.intro⟩, True.intro⟩, step254303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101681 : Forces 13 101 11 [1,2,0,7,0,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167125⟩, True.intro⟩, step167126⟩, True.intro⟩, True.intro⟩, step167127⟩, True.intro⟩, step167128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167129 : Forces 13 101 12 [1,2,0,7,0,6,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167130 : Forces 13 101 12 [1,2,11,7,0,6,0,10,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step167131 : Forces 13 101 12 [1,2,0,7,11,6,0,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254304 : Forces 13 101 13 [1,2,0,7,0,6,11,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254305 : Forces 13 101 13 [1,2,12,7,0,6,11,10,8,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step254306 : Forces 13 101 13 [1,2,0,7,12,6,11,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254307 : Forces 13 101 13 [1,2,0,7,0,6,11,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167132 : Forces 13 101 12 [1,2,0,7,0,6,11,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254305⟩, True.intro⟩, step254306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167133 : Forces 13 101 12 [1,2,0,7,0,6,0,10,8,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101682 : Forces 13 101 11 [1,2,0,7,0,6,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167130⟩, True.intro⟩, step167131⟩, True.intro⟩, step167132⟩, True.intro⟩, True.intro⟩, step167133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167134 : Forces 13 101 12 [1,2,0,7,0,6,0,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167135 : Forces 13 101 12 [1,2,11,7,0,6,0,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167136 : Forces 13 101 12 [1,2,0,7,11,6,0,0,8,10,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167137 : Forces 13 101 12 [1,2,0,7,0,6,11,0,8,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step167138 : Forces 13 101 12 [1,2,0,7,0,6,0,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101683 : Forces 13 101 11 [1,2,0,7,0,6,0,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step167134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167135⟩, True.intro⟩, step167136⟩, True.intro⟩, step167137⟩, step167138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51278 : Forces 13 101 10 [1,2,0,7,0,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101679⟩, True.intro⟩, step101680⟩, True.intro⟩, step101681⟩, step101682⟩, True.intro⟩, step101683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22849 : Forces 13 101 9 [1,2,0,7,0,6,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51278
  decide +kernel

theorem step101684 : Forces 13 101 11 [1,2,0,7,0,6,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101685 : Forces 13 101 11 [1,2,10,7,0,6,0,0,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step101686 : Forces 13 101 11 [1,2,0,7,10,6,0,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step167139 : Forces 13 101 12 [1,2,0,7,0,6,10,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167140 : Forces 13 101 12 [1,2,11,7,0,6,10,0,0,8,4,5] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step167141 : Forces 13 101 12 [1,2,0,7,11,6,10,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step349694 : Forces 13 101 14 [1,2,0,7,0,6,10,11,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349695 : Forces 13 101 14 [1,2,13,7,0,6,10,11,0,8,4,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step404227 : Forces 13 101 15 [1,2,0,7,13,6,10,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404228 : Forces 13 101 15 [1,2,14,7,13,6,10,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404229 : Forces 13 101 15 [1,2,0,7,13,6,10,11,14,8,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step349696 : Forces 13 101 14 [1,2,0,7,13,6,10,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step404227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349697 : Forces 13 101 14 [1,2,0,7,0,6,10,11,13,8,4,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step254308 : Forces 13 101 13 [1,2,0,7,0,6,10,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step349694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349695⟩, True.intro⟩, step349696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167142 : Forces 13 101 12 [1,2,0,7,0,6,10,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254308
  decide +kernel

theorem step167143 : Forces 13 101 12 [1,2,0,7,0,6,10,0,11,8,4,5] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x26420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step101687 : Forces 13 101 11 [1,2,0,7,0,6,10,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step167139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167140⟩, True.intro⟩, step167141⟩, True.intro⟩, True.intro⟩, step167142⟩, step167143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167144 : Forces 13 101 12 [1,2,0,7,0,6,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167145 : Forces 13 101 12 [1,2,11,7,0,6,0,10,0,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step167146 : Forces 13 101 12 [1,2,0,7,11,6,0,10,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step167147 : Forces 13 101 12 [1,2,0,7,0,6,11,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167148 : Forces 13 101 12 [1,2,0,7,0,6,0,10,11,8,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101688 : Forces 13 101 11 [1,2,0,7,0,6,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step167144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167145⟩, True.intro⟩, step167146⟩, True.intro⟩, step167147⟩, True.intro⟩, step167148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101689 : Forces 13 101 11 [1,2,0,7,0,6,0,0,10,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step51279 : Forces 13 101 10 [1,2,0,7,0,6,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101685⟩, True.intro⟩, step101686⟩, True.intro⟩, step101687⟩, step101688⟩, step101689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22850 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51279
  decide +kernel

theorem step10639 : Forces 13 101 8 [1,2,0,7,0,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22845⟩, True.intro⟩, step22846⟩, True.intro⟩, step22847⟩, step22848⟩, step22849⟩, step22850⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
