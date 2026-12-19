import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75146 : Forces 13 101 10 [1,7,0,3,0,5,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step75147 : Forces 13 101 10 [1,7,9,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step134992 : Forces 13 101 11 [1,7,0,3,9,5,0,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step134993 : Forces 13 101 11 [1,7,10,3,9,5,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 17 ?_
  decide +kernel

theorem step134994 : Forces 13 101 11 [1,7,0,3,9,5,10,0,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19659250712830841442083c618830c2),(1,p 0x6594c841c420c2c418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step134995 : Forces 13 101 11 [1,7,0,3,9,5,0,10,0,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step211278 : Forces 13 101 12 [1,7,0,3,9,5,0,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211279 : Forces 13 101 12 [1,7,11,3,9,5,0,0,10,0,4,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step377282 : Forces 13 101 14 [1,7,0,3,9,5,11,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377283 : Forces 13 101 14 [1,7,13,3,9,5,11,0,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377284 : Forces 13 101 14 [1,7,0,3,9,5,11,13,10,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step377285 : Forces 13 101 14 [1,7,0,3,9,5,11,0,10,13,4,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step303806 : Forces 13 101 13 [1,7,0,3,9,5,11,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step377282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377284⟩, True.intro⟩, step377285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211280 : Forces 13 101 12 [1,7,0,3,9,5,11,0,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step303806
  decide +kernel

theorem step211281 : Forces 13 101 12 [1,7,0,3,9,5,0,11,10,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839441c834618830c2),(1667,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step211282 : Forces 13 101 12 [1,7,0,3,9,5,0,0,10,11,4,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step134996 : Forces 13 101 11 [1,7,0,3,9,5,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211280⟩, step211281⟩, True.intro⟩, step211282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134997 : Forces 13 101 11 [1,7,0,3,9,5,0,0,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step75148 : Forces 13 101 10 [1,7,0,3,9,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step134992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134994⟩, step134995⟩, step134996⟩, step134997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134998 : Forces 13 101 11 [1,7,0,3,0,5,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step134999 : Forces 13 101 11 [1,7,10,3,0,5,9,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061a3148)] ?_
  decide +kernel

theorem step211283 : Forces 13 101 12 [1,7,0,3,10,5,9,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step211284 : Forces 13 101 12 [1,7,11,3,10,5,9,0,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step303807 : Forces 13 101 13 [1,7,0,3,10,5,9,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step303808 : Forces 13 101 13 [1,7,12,3,10,5,9,11,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step303809 : Forces 13 101 13 [1,7,0,3,10,5,9,11,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step303810 : Forces 13 101 13 [1,7,0,3,10,5,9,11,0,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211285 : Forces 13 101 12 [1,7,0,3,10,5,9,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step303807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303809⟩, step303810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303811 : Forces 13 101 13 [1,7,0,3,10,5,9,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303812 : Forces 13 101 13 [1,7,12,3,10,5,9,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step303813 : Forces 13 101 13 [1,7,0,3,10,5,9,12,11,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520528e3c618830c2),(2308,p 0x5294)] ?_
  decide +kernel

theorem step303814 : Forces 13 101 13 [1,7,0,3,10,5,9,0,11,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211286 : Forces 13 101 12 [1,7,0,3,10,5,9,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step303811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303813⟩, True.intro⟩, step303814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211287 : Forces 13 101 12 [1,7,0,3,10,5,9,0,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step135000 : Forces 13 101 11 [1,7,0,3,10,5,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step211283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211285⟩, step211286⟩, step211287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211288 : Forces 13 101 12 [1,7,0,3,0,5,9,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211289 : Forces 13 101 12 [1,7,11,3,0,5,9,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step211290 : Forces 13 101 12 [1,7,0,3,11,5,9,10,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step303815 : Forces 13 101 13 [1,7,0,3,0,5,9,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303816 : Forces 13 101 13 [1,7,12,3,0,5,9,10,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step377286 : Forces 13 101 14 [1,7,0,3,12,5,9,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377287 : Forces 13 101 14 [1,7,13,3,12,5,9,10,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step377288 : Forces 13 101 14 [1,7,0,3,12,5,9,10,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step303817 : Forces 13 101 13 [1,7,0,3,12,5,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step377286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377289 : Forces 13 101 14 [1,7,0,3,0,5,9,10,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377290 : Forces 13 101 14 [1,7,13,3,0,5,9,10,11,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377291 : Forces 13 101 14 [1,7,0,3,13,5,9,10,11,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step303818 : Forces 13 101 13 [1,7,0,3,0,5,9,10,11,12,4,2] [] Required := by
  refine splitGap ?_ step377289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377290⟩, True.intro⟩, step377291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211291 : Forces 13 101 12 [1,7,0,3,0,5,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step303815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303816⟩, True.intro⟩, step303817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303819 : Forces 13 101 13 [1,7,0,3,0,5,9,10,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303820 : Forces 13 101 13 [1,7,12,3,0,5,9,10,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step303821 : Forces 13 101 13 [1,7,0,3,12,5,9,10,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step377292 : Forces 13 101 14 [1,7,0,3,0,5,9,10,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377293 : Forces 13 101 14 [1,7,13,3,0,5,9,10,12,11,4,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step377294 : Forces 13 101 14 [1,7,0,3,13,5,9,10,12,11,4,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step303822 : Forces 13 101 13 [1,7,0,3,0,5,9,10,12,11,4,2] [] Required := by
  refine splitGap ?_ step377292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377293⟩, True.intro⟩, step377294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211292 : Forces 13 101 12 [1,7,0,3,0,5,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step303819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303820⟩, True.intro⟩, step303821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135001 : Forces 13 101 11 [1,7,0,3,0,5,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step211288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211289⟩, True.intro⟩, step211290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211291⟩, step211292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211293 : Forces 13 101 12 [1,7,0,3,0,5,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211294 : Forces 13 101 12 [1,7,11,3,0,5,9,0,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step211295 : Forces 13 101 12 [1,7,0,3,11,5,9,0,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step303823 : Forces 13 101 13 [1,7,0,3,0,5,9,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303824 : Forces 13 101 13 [1,7,12,3,0,5,9,11,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step303825 : Forces 13 101 13 [1,7,0,3,12,5,9,11,10,0,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step377295 : Forces 13 101 14 [1,7,0,3,0,5,9,11,10,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377296 : Forces 13 101 14 [1,7,13,3,0,5,9,11,10,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377297 : Forces 13 101 14 [1,7,0,3,13,5,9,11,10,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step303826 : Forces 13 101 13 [1,7,0,3,0,5,9,11,10,12,4,2] [] Required := by
  refine splitGap ?_ step377295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377296⟩, True.intro⟩, step377297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211296 : Forces 13 101 12 [1,7,0,3,0,5,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step303823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303824⟩, True.intro⟩, step303825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303827 : Forces 13 101 13 [1,7,0,3,0,5,9,0,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303828 : Forces 13 101 13 [1,7,12,3,0,5,9,0,10,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step303829 : Forces 13 101 13 [1,7,0,3,12,5,9,0,10,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step303830 : Forces 13 101 13 [1,7,0,3,0,5,9,12,10,11,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step211297 : Forces 13 101 12 [1,7,0,3,0,5,9,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step303827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303828⟩, True.intro⟩, step303829⟩, True.intro⟩, True.intro⟩, step303830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135002 : Forces 13 101 11 [1,7,0,3,0,5,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211294⟩, True.intro⟩, step211295⟩, True.intro⟩, True.intro⟩, step211296⟩, True.intro⟩, step211297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135003 : Forces 13 101 11 [1,7,0,3,0,5,9,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75149 : Forces 13 101 10 [1,7,0,3,0,5,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step134998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134999⟩, True.intro⟩, step135000⟩, True.intro⟩, True.intro⟩, step135001⟩, step135002⟩, step135003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135004 : Forces 13 101 11 [1,7,0,3,0,5,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135005 : Forces 13 101 11 [1,7,10,3,0,5,0,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step211298 : Forces 13 101 12 [1,7,0,3,10,5,0,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step211299 : Forces 13 101 12 [1,7,11,3,10,5,0,9,0,0,4,2] [] Required := by
  refine collision 1 3 3 6 18 ?_
  decide +kernel

theorem step303831 : Forces 13 101 13 [1,7,0,3,10,5,11,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step303832 : Forces 13 101 13 [1,7,12,3,10,5,11,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step303833 : Forces 13 101 13 [1,7,0,3,10,5,11,9,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step303834 : Forces 13 101 13 [1,7,0,3,10,5,11,9,0,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211300 : Forces 13 101 12 [1,7,0,3,10,5,11,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step303831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303833⟩, step303834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303835 : Forces 13 101 13 [1,7,0,3,10,5,0,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303836 : Forces 13 101 13 [1,7,12,3,10,5,0,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step303837 : Forces 13 101 13 [1,7,0,3,10,5,12,9,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step303838 : Forces 13 101 13 [1,7,0,3,10,5,0,9,11,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211301 : Forces 13 101 12 [1,7,0,3,10,5,0,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step303835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303837⟩, True.intro⟩, True.intro⟩, step303838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211302 : Forces 13 101 12 [1,7,0,3,10,5,0,9,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step135006 : Forces 13 101 11 [1,7,0,3,10,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step211298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211300⟩, True.intro⟩, step211301⟩, step211302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211303 : Forces 13 101 12 [1,7,0,3,0,5,10,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211304 : Forces 13 101 12 [1,7,11,3,0,5,10,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step211305 : Forces 13 101 12 [1,7,0,3,11,5,10,9,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step303839 : Forces 13 101 13 [1,7,0,3,0,5,10,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303840 : Forces 13 101 13 [1,7,12,3,0,5,10,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step303841 : Forces 13 101 13 [1,7,0,3,12,5,10,9,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step377298 : Forces 13 101 14 [1,7,0,3,0,5,10,9,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step377299 : Forces 13 101 14 [1,7,13,3,0,5,10,9,11,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377300 : Forces 13 101 14 [1,7,0,3,13,5,10,9,11,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step303842 : Forces 13 101 13 [1,7,0,3,0,5,10,9,11,12,4,2] [] Required := by
  refine splitGap ?_ step377298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377299⟩, True.intro⟩, step377300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211306 : Forces 13 101 12 [1,7,0,3,0,5,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step303839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303840⟩, True.intro⟩, step303841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211307 : Forces 13 101 12 [1,7,0,3,0,5,10,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135007 : Forces 13 101 11 [1,7,0,3,0,5,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step211303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211304⟩, True.intro⟩, step211305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211306⟩, step211307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211308 : Forces 13 101 12 [1,7,0,3,0,5,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211309 : Forces 13 101 12 [1,7,11,3,0,5,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step211310 : Forces 13 101 12 [1,7,0,3,11,5,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step303843 : Forces 13 101 13 [1,7,0,3,0,5,11,9,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303844 : Forces 13 101 13 [1,7,12,3,0,5,11,9,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step303845 : Forces 13 101 13 [1,7,0,3,12,5,11,9,10,0,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step303846 : Forces 13 101 13 [1,7,0,3,0,5,11,9,10,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211311 : Forces 13 101 12 [1,7,0,3,0,5,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step303843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303844⟩, True.intro⟩, step303845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303847 : Forces 13 101 13 [1,7,0,3,0,5,0,9,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303848 : Forces 13 101 13 [1,7,12,3,0,5,0,9,10,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step303849 : Forces 13 101 13 [1,7,0,3,12,5,0,9,10,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step303850 : Forces 13 101 13 [1,7,0,3,0,5,12,9,10,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step211312 : Forces 13 101 12 [1,7,0,3,0,5,0,9,10,11,4,2] [] Required := by
  refine splitGap ?_ step303847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303848⟩, True.intro⟩, step303849⟩, True.intro⟩, step303850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135008 : Forces 13 101 11 [1,7,0,3,0,5,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step211308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211309⟩, True.intro⟩, step211310⟩, True.intro⟩, step211311⟩, True.intro⟩, True.intro⟩, step211312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211313 : Forces 13 101 12 [1,7,0,3,0,5,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211314 : Forces 13 101 12 [1,7,11,3,0,5,0,9,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211315 : Forces 13 101 12 [1,7,0,3,11,5,0,9,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211316 : Forces 13 101 12 [1,7,0,3,0,5,11,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step303851 : Forces 13 101 13 [1,7,0,3,0,5,0,9,11,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303852 : Forces 13 101 13 [1,7,12,3,0,5,0,9,11,10,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step303853 : Forces 13 101 13 [1,7,0,3,12,5,0,9,11,10,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step303854 : Forces 13 101 13 [1,7,0,3,0,5,12,9,11,10,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step211317 : Forces 13 101 12 [1,7,0,3,0,5,0,9,11,10,4,2] [] Required := by
  refine splitGap ?_ step303851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303852⟩, True.intro⟩, step303853⟩, True.intro⟩, step303854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135009 : Forces 13 101 11 [1,7,0,3,0,5,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step211313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211314⟩, True.intro⟩, step211315⟩, True.intro⟩, step211316⟩, True.intro⟩, step211317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75150 : Forces 13 101 10 [1,7,0,3,0,5,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step135004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135005⟩, True.intro⟩, step135006⟩, True.intro⟩, step135007⟩, True.intro⟩, step135008⟩, step135009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135010 : Forces 13 101 11 [1,7,0,3,0,5,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135011 : Forces 13 101 11 [1,7,10,3,0,5,0,0,9,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step211318 : Forces 13 101 12 [1,7,0,3,10,5,0,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211319 : Forces 13 101 12 [1,7,11,3,10,5,0,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 6 18 ?_
  decide +kernel

theorem step303855 : Forces 13 101 13 [1,7,0,3,10,5,11,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303856 : Forces 13 101 13 [1,7,12,3,10,5,11,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step418365 : Forces 13 101 15 [1,7,0,3,10,5,11,12,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418366 : Forces 13 101 15 [1,7,14,3,10,5,11,12,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step418367 : Forces 13 101 15 [1,7,0,3,10,5,11,12,9,14,4,2] [] Required := by
  refine collision 3 6 9 11 18 ?_
  decide +kernel

theorem step377301 : Forces 13 101 14 [1,7,0,3,10,5,11,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step418365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303857 : Forces 13 101 13 [1,7,0,3,10,5,11,12,9,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377301
  decide +kernel

theorem step303858 : Forces 13 101 13 [1,7,0,3,10,5,11,0,9,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211320 : Forces 13 101 12 [1,7,0,3,10,5,11,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step303855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303857⟩, True.intro⟩, step303858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303859 : Forces 13 101 13 [1,7,0,3,10,5,0,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303860 : Forces 13 101 13 [1,7,12,3,10,5,0,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step418368 : Forces 13 101 15 [1,7,0,3,10,5,12,11,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418369 : Forces 13 101 15 [1,7,14,3,10,5,12,11,9,0,4,2] [] Required := by
  refine collision 2 6 6 9 32 ?_
  decide +kernel

theorem step418370 : Forces 13 101 15 [1,7,0,3,10,5,12,11,9,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step377302 : Forces 13 101 14 [1,7,0,3,10,5,12,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step418368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303861 : Forces 13 101 13 [1,7,0,3,10,5,12,11,9,0,4,2] [] Required := by
  refine advance 3 5 ?_ step377302
  decide +kernel

theorem step303862 : Forces 13 101 13 [1,7,0,3,10,5,0,11,9,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211321 : Forces 13 101 12 [1,7,0,3,10,5,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step303859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303861⟩, True.intro⟩, True.intro⟩, step303862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211322 : Forces 13 101 12 [1,7,0,3,10,5,0,0,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step135012 : Forces 13 101 11 [1,7,0,3,10,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step211318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211320⟩, step211321⟩, True.intro⟩, step211322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211323 : Forces 13 101 12 [1,7,0,3,0,5,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step303863 : Forces 13 101 13 [1,7,11,3,0,5,10,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step303864 : Forces 13 101 13 [1,7,11,3,12,5,10,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303865 : Forces 13 101 13 [1,7,11,3,0,5,10,12,9,0,4,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step303866 : Forces 13 101 13 [1,7,11,3,0,5,10,0,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211324 : Forces 13 101 12 [1,7,11,3,0,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step303863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303864⟩, True.intro⟩, True.intro⟩, step303865⟩, True.intro⟩, step303866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303867 : Forces 13 101 13 [1,7,0,3,11,5,10,0,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303868 : Forces 13 101 13 [1,7,12,3,11,5,10,0,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step377303 : Forces 13 101 14 [1,7,0,3,11,5,10,12,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377304 : Forces 13 101 14 [1,7,13,3,11,5,10,12,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step377305 : Forces 13 101 14 [1,7,0,3,11,5,10,12,9,13,4,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303869 : Forces 13 101 13 [1,7,0,3,11,5,10,12,9,0,4,2] [] Required := by
  refine splitGap ?_ step377303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303870 : Forces 13 101 13 [1,7,0,3,11,5,10,0,9,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step211325 : Forces 13 101 12 [1,7,0,3,11,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step303867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303869⟩, True.intro⟩, step303870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303871 : Forces 13 101 13 [1,7,0,3,0,5,10,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303872 : Forces 13 101 13 [1,7,12,3,0,5,10,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step303873 : Forces 13 101 13 [1,7,0,3,12,5,10,11,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step303874 : Forces 13 101 13 [1,7,0,3,0,5,10,11,9,12,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step211326 : Forces 13 101 12 [1,7,0,3,0,5,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step303871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303872⟩, True.intro⟩, step303873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211327 : Forces 13 101 12 [1,7,0,3,0,5,10,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135013 : Forces 13 101 11 [1,7,0,3,0,5,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step211323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211324⟩, True.intro⟩, step211325⟩, True.intro⟩, True.intro⟩, step211326⟩, True.intro⟩, step211327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211328 : Forces 13 101 12 [1,7,0,3,0,5,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211329 : Forces 13 101 12 [1,7,11,3,0,5,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step211330 : Forces 13 101 12 [1,7,0,3,11,5,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step303875 : Forces 13 101 13 [1,7,0,3,0,5,11,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303876 : Forces 13 101 13 [1,7,12,3,0,5,11,10,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step377306 : Forces 13 101 14 [1,7,0,3,12,5,11,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step377307 : Forces 13 101 14 [1,7,13,3,12,5,11,10,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step377308 : Forces 13 101 14 [1,7,0,3,12,5,11,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step303877 : Forces 13 101 13 [1,7,0,3,12,5,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step377306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303878 : Forces 13 101 13 [1,7,0,3,0,5,11,10,9,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211331 : Forces 13 101 12 [1,7,0,3,0,5,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step303875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303876⟩, True.intro⟩, step303877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303879 : Forces 13 101 13 [1,7,0,3,0,5,0,10,9,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303880 : Forces 13 101 13 [1,7,12,3,0,5,0,10,9,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step303881 : Forces 13 101 13 [1,7,0,3,12,5,0,10,9,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step303882 : Forces 13 101 13 [1,7,0,3,0,5,12,10,9,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step211332 : Forces 13 101 12 [1,7,0,3,0,5,0,10,9,11,4,2] [] Required := by
  refine splitGap ?_ step303879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303880⟩, True.intro⟩, step303881⟩, True.intro⟩, step303882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135014 : Forces 13 101 11 [1,7,0,3,0,5,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step211328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211329⟩, True.intro⟩, step211330⟩, True.intro⟩, step211331⟩, True.intro⟩, True.intro⟩, step211332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211333 : Forces 13 101 12 [1,7,0,3,0,5,0,0,9,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211334 : Forces 13 101 12 [1,7,11,3,0,5,0,0,9,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211335 : Forces 13 101 12 [1,7,0,3,11,5,0,0,9,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211336 : Forces 13 101 12 [1,7,0,3,0,5,11,0,9,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step303883 : Forces 13 101 13 [1,7,0,3,0,5,0,11,9,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303884 : Forces 13 101 13 [1,7,12,3,0,5,0,11,9,10,4,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step303885 : Forces 13 101 13 [1,7,0,3,12,5,0,11,9,10,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step303886 : Forces 13 101 13 [1,7,0,3,0,5,12,11,9,10,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step211337 : Forces 13 101 12 [1,7,0,3,0,5,0,11,9,10,4,2] [] Required := by
  refine splitGap ?_ step303883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303884⟩, True.intro⟩, step303885⟩, True.intro⟩, step303886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135015 : Forces 13 101 11 [1,7,0,3,0,5,0,0,9,10,4,2] [] Required := by
  refine splitGap ?_ step211333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211334⟩, True.intro⟩, step211335⟩, True.intro⟩, step211336⟩, step211337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75151 : Forces 13 101 10 [1,7,0,3,0,5,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step135010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135011⟩, True.intro⟩, step135012⟩, True.intro⟩, step135013⟩, step135014⟩, True.intro⟩, step135015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135016 : Forces 13 101 11 [1,7,0,3,0,5,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135017 : Forces 13 101 11 [1,7,10,3,0,5,0,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step135018 : Forces 13 101 11 [1,7,0,3,10,5,0,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step135019 : Forces 13 101 11 [1,7,0,3,0,5,10,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step211338 : Forces 13 101 12 [1,7,0,3,0,5,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211339 : Forces 13 101 12 [1,7,11,3,0,5,0,10,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step303887 : Forces 13 101 13 [1,7,0,3,11,5,0,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303888 : Forces 13 101 13 [1,7,12,3,11,5,0,10,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303889 : Forces 13 101 13 [1,7,0,3,11,5,12,10,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x94a420c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step449913 : Forces 13 101 18 [1,7,0,3,11,5,0,10,12,9,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step449914 : Forces 13 101 18 [1,7,17,3,11,5,0,10,12,9,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step449915 : Forces 13 101 18 [1,7,0,3,11,5,17,10,12,9,4,2] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step446663 : Forces 13 101 17 [1,7,0,3,11,5,0,10,12,9,4,2] [] Required := by
  refine splitGap ?_ step449913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438577 : Forces 13 101 16 [1,7,0,3,11,5,0,10,12,9,4,2] [] Required := by
  refine advance 4 6 ?_ step446663
  decide +kernel

theorem step418371 : Forces 13 101 15 [1,7,0,3,11,5,0,10,12,9,4,2] [] Required := by
  refine advance 9 12 ?_ step438577
  decide +kernel

theorem step377309 : Forces 13 101 14 [1,7,0,3,11,5,0,10,12,9,4,2] [] Required := by
  refine advance 3 5 ?_ step418371
  decide +kernel

theorem step303890 : Forces 13 101 13 [1,7,0,3,11,5,0,10,12,9,4,2] [] Required := by
  refine advance 9 11 ?_ step377309
  decide +kernel

theorem step211340 : Forces 13 101 12 [1,7,0,3,11,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step303887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303889⟩, True.intro⟩, step303890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303891 : Forces 13 101 13 [1,7,0,3,0,5,11,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303892 : Forces 13 101 13 [1,7,12,3,0,5,11,10,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303893 : Forces 13 101 13 [1,7,0,3,12,5,11,10,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303894 : Forces 13 101 13 [1,7,0,3,0,5,11,10,12,9,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step211341 : Forces 13 101 12 [1,7,0,3,0,5,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step303891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303892⟩, True.intro⟩, step303893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303895 : Forces 13 101 13 [1,7,0,3,0,5,0,10,11,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303896 : Forces 13 101 13 [1,7,12,3,0,5,0,10,11,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303897 : Forces 13 101 13 [1,7,0,3,12,5,0,10,11,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418372 : Forces 13 101 15 [1,7,0,3,0,5,12,10,11,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418373 : Forces 13 101 15 [1,7,14,3,0,5,12,10,11,9,4,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step418374 : Forces 13 101 15 [1,7,0,3,14,5,12,10,11,9,4,2] [] Required := by
  refine collision 3 7 7 11 34 ?_
  decide +kernel

theorem step377310 : Forces 13 101 14 [1,7,0,3,0,5,12,10,11,9,4,2] [] Required := by
  refine splitGap ?_ step418372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418373⟩, True.intro⟩, step418374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303898 : Forces 13 101 13 [1,7,0,3,0,5,12,10,11,9,4,2] [] Required := by
  refine advance 9 11 ?_ step377310
  decide +kernel

theorem step211342 : Forces 13 101 12 [1,7,0,3,0,5,0,10,11,9,4,2] [] Required := by
  refine splitGap ?_ step303895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303896⟩, True.intro⟩, step303897⟩, True.intro⟩, step303898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135020 : Forces 13 101 11 [1,7,0,3,0,5,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step211338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211339⟩, True.intro⟩, step211340⟩, True.intro⟩, step211341⟩, True.intro⟩, step211342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211343 : Forces 13 101 12 [1,7,0,3,0,5,0,0,10,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211344 : Forces 13 101 12 [1,7,11,3,0,5,0,0,10,9,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step211345 : Forces 13 101 12 [1,7,0,3,11,5,0,0,10,9,4,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step303899 : Forces 13 101 13 [1,7,0,3,0,5,11,0,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303900 : Forces 13 101 13 [1,7,12,3,0,5,11,0,10,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303901 : Forces 13 101 13 [1,7,0,3,12,5,11,0,10,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303902 : Forces 13 101 13 [1,7,0,3,0,5,11,12,10,9,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step211346 : Forces 13 101 12 [1,7,0,3,0,5,11,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step303899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303900⟩, True.intro⟩, step303901⟩, True.intro⟩, True.intro⟩, step303902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303903 : Forces 13 101 13 [1,7,0,3,0,5,0,11,10,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303904 : Forces 13 101 13 [1,7,12,3,0,5,0,11,10,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303905 : Forces 13 101 13 [1,7,0,3,12,5,0,11,10,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303906 : Forces 13 101 13 [1,7,0,3,0,5,12,11,10,9,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step211347 : Forces 13 101 12 [1,7,0,3,0,5,0,11,10,9,4,2] [] Required := by
  refine splitGap ?_ step303903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303904⟩, True.intro⟩, step303905⟩, True.intro⟩, step303906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135021 : Forces 13 101 11 [1,7,0,3,0,5,0,0,10,9,4,2] [] Required := by
  refine splitGap ?_ step211343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211344⟩, True.intro⟩, step211345⟩, True.intro⟩, step211346⟩, step211347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75152 : Forces 13 101 10 [1,7,0,3,0,5,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step135016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135017⟩, True.intro⟩, step135018⟩, True.intro⟩, step135019⟩, step135020⟩, step135021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35282 : Forces 13 101 9 [1,7,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step75146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75147⟩, True.intro⟩, step75148⟩, True.intro⟩, step75149⟩, step75150⟩, step75151⟩, step75152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15793 : Forces 13 101 8 [1,7,0,3,0,5,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step35282
  decide +kernel

theorem step35283 : Forces 13 101 9 [1,0,7,3,0,5,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step35284 : Forces 13 101 9 [1,8,7,3,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step35285 : Forces 13 101 9 [1,0,7,3,8,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step35286 : Forces 13 101 9 [1,0,7,3,0,5,8,0,0,0,4,2] [] Required := by
  refine priced 10002 [(1000,p 0x32caa4a0e25061e394818a3122082),(667,p 0x19553210710830d14a4122082),(333,p 0xa5284210)] ?_
  decide +kernel

theorem step75153 : Forces 13 101 10 [1,0,7,3,0,5,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step75154 : Forces 13 101 10 [1,9,7,3,0,5,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step75155 : Forces 13 101 10 [1,0,7,3,9,5,0,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step211348 : Forces 13 101 12 [1,0,7,3,0,5,9,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step211349 : Forces 13 101 12 [1,11,7,3,0,5,9,8,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step211350 : Forces 13 101 12 [1,0,7,3,11,5,9,8,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step211351 : Forces 13 101 12 [1,0,7,3,0,5,9,8,11,0,4,2] [] Required := by
  refine priced 10003 [(952,p 0x32629229481e394818a3122082),(477,p 0x32629229481a314814a3122082)] ?_
  decide +kernel

theorem step211352 : Forces 13 101 12 [1,0,7,3,0,5,9,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135022 : Forces 13 101 11 [1,0,7,3,0,5,9,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step211348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step211349⟩, True.intro⟩, True.intro⟩, step211350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211351⟩, step211352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75156 : Forces 13 101 10 [1,0,7,3,0,5,9,8,0,0,4,2] [] Required := by
  refine advance 2 4 ?_ step135022
  decide +kernel

theorem step75157 : Forces 13 101 10 [1,0,7,3,0,5,0,8,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step75158 : Forces 13 101 10 [1,0,7,3,0,5,0,8,0,9,4,2] [] Required := by
  refine priced 10002 [(278,p 0xc98941320e61e314818a3122082),(833,p 0xc94941320e61e314818a3122082),(556,p 0xa92941120e61a294814a3122082),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step35287 : Forces 13 101 9 [1,0,7,3,0,5,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step75153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75154⟩, True.intro⟩, True.intro⟩, step75155⟩, True.intro⟩, step75156⟩, True.intro⟩, step75157⟩, step75158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35288 : Forces 13 101 9 [1,0,7,3,0,5,0,0,8,0,4,2] [] Required := by
  refine priced 10000 [(577,p 0x32629255324e61e314818a3122082),(192,p 0x32629255320e61e314818a3122082),(193,p 0x3262924d320e61e314818a3122082),(384,p 0x3262924d320e61e314814a3122082),(192,p 0x3262924d320e61a314814a3122082),(193,p 0x4cf1ce60e1882)] ?_
  decide +kernel

theorem step35289 : Forces 13 101 9 [1,0,7,3,0,5,0,0,0,8,4,2] [] Required := by
  refine priced 10002 [(833,p 0x1955320e61e314818a3122082),(834,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step15794 : Forces 13 101 8 [1,0,7,3,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35284⟩, True.intro⟩, True.intro⟩, step35285⟩, True.intro⟩, step35286⟩, step35287⟩, step35288⟩, step35289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15795 : Forces 13 101 8 [1,0,0,3,7,5,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

end Pure13L101
