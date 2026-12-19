import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28348 : Forces 14 118 11 [1,3,0,9,0,5,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step28349 : Forces 14 118 11 [1,3,10,9,0,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step28350 : Forces 14 118 11 [1,3,0,9,10,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28351 : Forces 14 118 11 [1,3,0,9,0,5,10,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step52407 : Forces 14 118 12 [1,3,0,9,0,5,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52408 : Forces 14 118 12 [1,3,11,9,0,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91558 : Forces 14 118 13 [1,3,0,9,11,5,0,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91559 : Forces 14 118 13 [1,3,12,9,11,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91560 : Forces 14 118 13 [1,3,0,9,11,5,12,10,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5024318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step161944 : Forces 14 118 15 [1,3,0,9,11,5,0,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161945 : Forces 14 118 15 [1,3,14,9,11,5,0,10,12,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185049 : Forces 14 118 18 [1,3,0,9,11,5,14,10,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185050 : Forces 14 118 18 [1,3,17,9,11,5,14,10,12,0,7,6,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step185051 : Forces 14 118 18 [1,3,0,9,11,5,14,10,12,17,7,6,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step181077 : Forces 14 118 17 [1,3,0,9,11,5,14,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step185049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174248 : Forces 14 118 16 [1,3,0,9,11,5,14,10,12,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step181077
  decide +kernel

theorem step161946 : Forces 14 118 15 [1,3,0,9,11,5,14,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174248
  decide +kernel

theorem step185052 : Forces 14 118 18 [1,3,0,9,11,5,0,10,12,14,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step185053 : Forces 14 118 18 [1,3,17,9,11,5,0,10,12,14,7,6,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step185054 : Forces 14 118 18 [1,3,0,9,11,5,17,10,12,14,7,6,2] [] Required := by
  refine collision 6 8 9 12 27 ?_
  decide +kernel

theorem step181078 : Forces 14 118 17 [1,3,0,9,11,5,0,10,12,14,7,6,2] [] Required := by
  refine splitGap ?_ step185052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174249 : Forces 14 118 16 [1,3,0,9,11,5,0,10,12,14,7,6,2] [] Required := by
  refine advance 4 6 ?_ step181078
  decide +kernel

theorem step161947 : Forces 14 118 15 [1,3,0,9,11,5,0,10,12,14,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174249
  decide +kernel

theorem step135326 : Forces 14 118 14 [1,3,0,9,11,5,0,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step161944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161946⟩, True.intro⟩, True.intro⟩, step161947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91561 : Forces 14 118 13 [1,3,0,9,11,5,0,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135326
  decide +kernel

theorem step91562 : Forces 14 118 13 [1,3,0,9,11,5,0,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step52409 : Forces 14 118 12 [1,3,0,9,11,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step91558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91560⟩, True.intro⟩, step91561⟩, step91562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91563 : Forces 14 118 13 [1,3,0,9,0,5,11,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91564 : Forces 14 118 13 [1,3,12,9,0,5,11,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91565 : Forces 14 118 13 [1,3,0,9,12,5,11,10,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step161948 : Forces 14 118 15 [1,3,0,9,0,5,11,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161949 : Forces 14 118 15 [1,3,14,9,0,5,11,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step185055 : Forces 14 118 18 [1,3,0,9,14,5,11,10,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185056 : Forces 14 118 18 [1,3,17,9,14,5,11,10,12,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185057 : Forces 14 118 18 [1,3,0,9,14,5,11,10,12,17,7,6,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step181079 : Forces 14 118 17 [1,3,0,9,14,5,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step185055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174250 : Forces 14 118 16 [1,3,0,9,14,5,11,10,12,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181079
  decide +kernel

theorem step161950 : Forces 14 118 15 [1,3,0,9,14,5,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174250
  decide +kernel

theorem step161951 : Forces 14 118 15 [1,3,0,9,0,5,11,10,12,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step135327 : Forces 14 118 14 [1,3,0,9,0,5,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step161948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161949⟩, True.intro⟩, step161950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91566 : Forces 14 118 13 [1,3,0,9,0,5,11,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135327
  decide +kernel

theorem step91567 : Forces 14 118 13 [1,3,0,9,0,5,11,10,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step52410 : Forces 14 118 12 [1,3,0,9,0,5,11,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step91563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91564⟩, True.intro⟩, step91565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91566⟩, step91567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91568 : Forces 14 118 13 [1,3,0,9,0,5,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91569 : Forces 14 118 13 [1,3,12,9,0,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91570 : Forces 14 118 13 [1,3,0,9,12,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step161952 : Forces 14 118 15 [1,3,0,9,0,5,12,10,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161953 : Forces 14 118 15 [1,3,14,9,0,5,12,10,11,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step181080 : Forces 14 118 17 [1,3,0,9,14,5,12,10,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181081 : Forces 14 118 17 [1,3,16,9,14,5,12,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step181082 : Forces 14 118 17 [1,3,0,9,14,5,12,10,11,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174251 : Forces 14 118 16 [1,3,0,9,14,5,12,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step181080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161954 : Forces 14 118 15 [1,3,0,9,14,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174251
  decide +kernel

theorem step161955 : Forces 14 118 15 [1,3,0,9,0,5,12,10,11,14,7,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step135328 : Forces 14 118 14 [1,3,0,9,0,5,12,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161953⟩, True.intro⟩, step161954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91571 : Forces 14 118 13 [1,3,0,9,0,5,12,10,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135328
  decide +kernel

theorem step91572 : Forces 14 118 13 [1,3,0,9,0,5,0,10,11,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52411 : Forces 14 118 12 [1,3,0,9,0,5,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step91568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91569⟩, True.intro⟩, step91570⟩, True.intro⟩, step91571⟩, True.intro⟩, True.intro⟩, step91572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52412 : Forces 14 118 12 [1,3,0,9,0,5,0,10,0,11,7,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xb94941120e61e314824418820c2),(667,p 0xb94941120e61e31481c318818c2)] ?_
  decide +kernel

theorem step28352 : Forces 14 118 11 [1,3,0,9,0,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step52407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52408⟩, True.intro⟩, step52409⟩, True.intro⟩, step52410⟩, True.intro⟩, step52411⟩, step52412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52413 : Forces 14 118 12 [1,3,0,9,0,5,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step52414 : Forces 14 118 12 [1,3,11,9,0,5,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91573 : Forces 14 118 13 [1,3,0,9,11,5,0,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step91574 : Forces 14 118 13 [1,3,12,9,11,5,0,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161956 : Forces 14 118 15 [1,3,0,9,11,5,12,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161957 : Forces 14 118 15 [1,3,14,9,11,5,12,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step186458 : Forces 14 118 19 [1,3,0,9,11,5,12,14,10,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186459 : Forces 14 118 19 [1,3,18,9,11,5,12,14,10,0,7,6,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step186460 : Forces 14 118 19 [1,3,0,9,11,5,12,14,10,18,7,6,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step185058 : Forces 14 118 18 [1,3,0,9,11,5,12,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step186458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181083 : Forces 14 118 17 [1,3,0,9,11,5,12,14,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step185058
  decide +kernel

theorem step174252 : Forces 14 118 16 [1,3,0,9,11,5,12,14,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step181083
  decide +kernel

theorem step161958 : Forces 14 118 15 [1,3,0,9,11,5,12,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174252
  decide +kernel

theorem step161959 : Forces 14 118 15 [1,3,0,9,11,5,12,0,10,14,7,6,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step135329 : Forces 14 118 14 [1,3,0,9,11,5,12,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161958⟩, True.intro⟩, step161959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91575 : Forces 14 118 13 [1,3,0,9,11,5,12,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135329
  decide +kernel

theorem step161960 : Forces 14 118 15 [1,3,0,9,11,5,0,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161961 : Forces 14 118 15 [1,3,14,9,11,5,0,12,10,0,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step185059 : Forces 14 118 18 [1,3,0,9,11,5,14,12,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185060 : Forces 14 118 18 [1,3,17,9,11,5,14,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step185061 : Forces 14 118 18 [1,3,0,9,11,5,14,12,10,17,7,6,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step181084 : Forces 14 118 17 [1,3,0,9,11,5,14,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174253 : Forces 14 118 16 [1,3,0,9,11,5,14,12,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step181084
  decide +kernel

theorem step161962 : Forces 14 118 15 [1,3,0,9,11,5,14,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174253
  decide +kernel

theorem step161963 : Forces 14 118 15 [1,3,0,9,11,5,0,12,10,14,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0x992730839439c834618830c2),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step135330 : Forces 14 118 14 [1,3,0,9,11,5,0,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161962⟩, True.intro⟩, True.intro⟩, step161963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91576 : Forces 14 118 13 [1,3,0,9,11,5,0,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135330
  decide +kernel

theorem step91577 : Forces 14 118 13 [1,3,0,9,11,5,0,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step52415 : Forces 14 118 12 [1,3,0,9,11,5,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91575⟩, step91576⟩, True.intro⟩, step91577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91578 : Forces 14 118 13 [1,3,0,9,0,5,11,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91579 : Forces 14 118 13 [1,3,12,9,0,5,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161964 : Forces 14 118 15 [1,3,0,9,12,5,11,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161965 : Forces 14 118 15 [1,3,14,9,12,5,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step186461 : Forces 14 118 19 [1,3,0,9,12,5,11,14,10,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186462 : Forces 14 118 19 [1,3,18,9,12,5,11,14,10,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step186463 : Forces 14 118 19 [1,3,0,9,12,5,11,14,10,18,7,6,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step185062 : Forces 14 118 18 [1,3,0,9,12,5,11,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step186461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181085 : Forces 14 118 17 [1,3,0,9,12,5,11,14,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step185062
  decide +kernel

theorem step174254 : Forces 14 118 16 [1,3,0,9,12,5,11,14,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181085
  decide +kernel

theorem step161966 : Forces 14 118 15 [1,3,0,9,12,5,11,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174254
  decide +kernel

theorem step161967 : Forces 14 118 15 [1,3,0,9,12,5,11,0,10,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135331 : Forces 14 118 14 [1,3,0,9,12,5,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161966⟩, True.intro⟩, step161967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91580 : Forces 14 118 13 [1,3,0,9,12,5,11,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135331
  decide +kernel

theorem step161968 : Forces 14 118 15 [1,3,0,9,0,5,11,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161969 : Forces 14 118 15 [1,3,14,9,0,5,11,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step161970 : Forces 14 118 15 [1,3,0,9,14,5,11,12,10,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step161971 : Forces 14 118 15 [1,3,0,9,0,5,11,12,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step135332 : Forces 14 118 14 [1,3,0,9,0,5,11,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161969⟩, True.intro⟩, step161970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91581 : Forces 14 118 13 [1,3,0,9,0,5,11,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135332
  decide +kernel

theorem step91582 : Forces 14 118 13 [1,3,0,9,0,5,11,0,10,12,7,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52416 : Forces 14 118 12 [1,3,0,9,0,5,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91579⟩, True.intro⟩, step91580⟩, True.intro⟩, True.intro⟩, step91581⟩, True.intro⟩, step91582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91583 : Forces 14 118 13 [1,3,0,9,0,5,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91584 : Forces 14 118 13 [1,3,12,9,0,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91585 : Forces 14 118 13 [1,3,0,9,12,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step161972 : Forces 14 118 15 [1,3,0,9,0,5,12,11,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161973 : Forces 14 118 15 [1,3,14,9,0,5,12,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step161974 : Forces 14 118 15 [1,3,0,9,14,5,12,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step161975 : Forces 14 118 15 [1,3,0,9,0,5,12,11,10,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135333 : Forces 14 118 14 [1,3,0,9,0,5,12,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161973⟩, True.intro⟩, step161974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91586 : Forces 14 118 13 [1,3,0,9,0,5,12,11,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135333
  decide +kernel

theorem step91587 : Forces 14 118 13 [1,3,0,9,0,5,0,11,10,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52417 : Forces 14 118 12 [1,3,0,9,0,5,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91584⟩, True.intro⟩, step91585⟩, True.intro⟩, step91586⟩, True.intro⟩, True.intro⟩, step91587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52418 : Forces 14 118 12 [1,3,0,9,0,5,0,0,10,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28353 : Forces 14 118 11 [1,3,0,9,0,5,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step52413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52414⟩, True.intro⟩, step52415⟩, True.intro⟩, step52416⟩, step52417⟩, True.intro⟩, step52418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28354 : Forces 14 118 11 [1,3,0,9,0,5,0,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14962 : Forces 14 118 10 [1,3,0,9,0,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28349⟩, True.intro⟩, step28350⟩, True.intro⟩, step28351⟩, step28352⟩, step28353⟩, step28354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28355 : Forces 14 118 11 [1,3,0,0,9,5,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step28356 : Forces 14 118 11 [1,3,10,0,9,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step28357 : Forces 14 118 11 [1,3,0,10,9,5,0,0,0,0,7,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36dae992730839439c834618830c2),(769,p 0x154d13c739818c6),(1539,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step28358 : Forces 14 118 11 [1,3,0,0,9,5,10,0,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step52419 : Forces 14 118 12 [1,3,0,0,9,5,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52420 : Forces 14 118 12 [1,3,11,0,9,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91588 : Forces 14 118 13 [1,3,0,11,9,5,0,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91589 : Forces 14 118 13 [1,3,12,11,9,5,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91590 : Forces 14 118 13 [1,3,0,11,9,5,12,10,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5024318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step91591 : Forces 14 118 13 [1,3,0,11,9,5,0,10,12,0,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48b520992730839439c834618830c2),(1667,p 0xa52839ce),(833,p 0x39ce)] ?_
  decide +kernel

theorem step91592 : Forces 14 118 13 [1,3,0,11,9,5,0,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step52421 : Forces 14 118 12 [1,3,0,11,9,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step91588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91590⟩, True.intro⟩, step91591⟩, step91592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52422 : Forces 14 118 12 [1,3,0,0,9,5,11,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step91593 : Forces 14 118 13 [1,3,0,0,9,5,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91594 : Forces 14 118 13 [1,3,12,0,9,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91595 : Forces 14 118 13 [1,3,0,12,9,5,0,10,11,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91596 : Forces 14 118 13 [1,3,0,0,9,5,12,10,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91597 : Forces 14 118 13 [1,3,0,0,9,5,0,10,11,12,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step52423 : Forces 14 118 12 [1,3,0,0,9,5,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step91593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91594⟩, step91595⟩, True.intro⟩, True.intro⟩, step91596⟩, True.intro⟩, True.intro⟩, step91597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52424 : Forces 14 118 12 [1,3,0,0,9,5,0,10,0,11,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0xd9a941524e612728f34618830c2),(1250,p 0xa9294111ce60e728d1c318818c2),(416,p 0x25290e738b1c318818c2)] ?_
  decide +kernel

theorem step28359 : Forces 14 118 11 [1,3,0,0,9,5,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step52419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52420⟩, step52421⟩, True.intro⟩, True.intro⟩, step52422⟩, True.intro⟩, step52423⟩, step52424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52425 : Forces 14 118 12 [1,3,0,0,9,5,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step52426 : Forces 14 118 12 [1,3,11,0,9,5,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step52427 : Forces 14 118 12 [1,3,0,11,9,5,0,0,10,0,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b35492e992730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0x2239ce)] ?_
  decide +kernel

theorem step52428 : Forces 14 118 12 [1,3,0,0,9,5,11,0,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step91598 : Forces 14 118 13 [1,3,0,0,9,5,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91599 : Forces 14 118 13 [1,3,12,0,9,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91600 : Forces 14 118 13 [1,3,0,12,9,5,0,11,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91601 : Forces 14 118 13 [1,3,0,0,9,5,12,11,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91602 : Forces 14 118 13 [1,3,0,0,9,5,0,11,10,12,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step52429 : Forces 14 118 12 [1,3,0,0,9,5,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91599⟩, step91600⟩, True.intro⟩, True.intro⟩, step91601⟩, True.intro⟩, True.intro⟩, step91602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52430 : Forces 14 118 12 [1,3,0,0,9,5,0,0,10,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step28360 : Forces 14 118 11 [1,3,0,0,9,5,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step52425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52426⟩, step52427⟩, True.intro⟩, True.intro⟩, step52428⟩, step52429⟩, True.intro⟩, step52430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28361 : Forces 14 118 11 [1,3,0,0,9,5,0,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14963 : Forces 14 118 10 [1,3,0,0,9,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28356⟩, step28357⟩, True.intro⟩, True.intro⟩, step28358⟩, step28359⟩, step28360⟩, step28361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28362 : Forces 14 118 11 [1,3,0,0,0,5,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c4a0c44f34518828c2),(2,p 0x6d554941c420c3cd24418820c2),(2,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28363 : Forces 14 118 11 [1,3,10,0,0,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step28364 : Forces 14 118 11 [1,3,0,10,0,5,9,0,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step28365 : Forces 14 118 11 [1,3,0,0,10,5,9,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28366 : Forces 14 118 11 [1,3,0,0,0,5,9,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a503491c318818c2),(3334,p 0x152529162108)] ?_
  decide +kernel

theorem step52431 : Forces 14 118 12 [1,3,0,0,0,5,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step52432 : Forces 14 118 12 [1,3,11,0,0,5,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step52433 : Forces 14 118 12 [1,3,0,11,0,5,9,0,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step52434 : Forces 14 118 12 [1,3,0,0,11,5,9,0,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step52435 : Forces 14 118 12 [1,3,0,0,0,5,9,11,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb52452903cd24418820c2),(1,p 0x5a943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step52436 : Forces 14 118 12 [1,3,0,0,0,5,9,0,10,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28367 : Forces 14 118 11 [1,3,0,0,0,5,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step52431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52432⟩, step52433⟩, step52434⟩, True.intro⟩, True.intro⟩, step52435⟩, True.intro⟩, step52436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28368 : Forces 14 118 11 [1,3,0,0,0,5,9,0,0,10,7,6,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step14964 : Forces 14 118 10 [1,3,0,0,0,5,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28363⟩, step28364⟩, step28365⟩, True.intro⟩, True.intro⟩, step28366⟩, step28367⟩, step28368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28369 : Forces 14 118 11 [1,3,0,0,0,5,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step28370 : Forces 14 118 11 [1,3,10,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step52437 : Forces 14 118 12 [1,3,0,10,0,5,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52438 : Forces 14 118 12 [1,3,11,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91603 : Forces 14 118 13 [1,3,0,10,11,5,0,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91604 : Forces 14 118 13 [1,3,12,10,11,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91605 : Forces 14 118 13 [1,3,0,10,11,5,12,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91606 : Forces 14 118 13 [1,3,0,10,11,5,0,9,12,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step91607 : Forces 14 118 13 [1,3,0,10,11,5,0,9,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525044839839ca24418820c2),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step52439 : Forces 14 118 12 [1,3,0,10,11,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step91603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91605⟩, True.intro⟩, step91606⟩, step91607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91608 : Forces 14 118 13 [1,3,0,10,0,5,11,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91609 : Forces 14 118 13 [1,3,12,10,0,5,11,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step91610 : Forces 14 118 13 [1,3,0,10,12,5,11,9,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5024318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step161976 : Forces 14 118 15 [1,3,0,10,0,5,11,9,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161977 : Forces 14 118 15 [1,3,14,10,0,5,11,9,12,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x354a1a2948),(1,p 0xa528314a)] ?_
  decide +kernel

theorem step185063 : Forces 14 118 18 [1,3,0,10,14,5,11,9,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185064 : Forces 14 118 18 [1,3,17,10,14,5,11,9,12,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185065 : Forces 14 118 18 [1,3,0,10,14,5,11,9,12,17,7,6,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step181086 : Forces 14 118 17 [1,3,0,10,14,5,11,9,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step185063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174255 : Forces 14 118 16 [1,3,0,10,14,5,11,9,12,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181086
  decide +kernel

theorem step161978 : Forces 14 118 15 [1,3,0,10,14,5,11,9,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174255
  decide +kernel

theorem step161979 : Forces 14 118 15 [1,3,0,10,0,5,11,9,12,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135334 : Forces 14 118 14 [1,3,0,10,0,5,11,9,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step161976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161977⟩, True.intro⟩, step161978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91611 : Forces 14 118 13 [1,3,0,10,0,5,11,9,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135334
  decide +kernel

theorem step91612 : Forces 14 118 13 [1,3,0,10,0,5,11,9,0,12,7,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step52440 : Forces 14 118 12 [1,3,0,10,0,5,11,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step91608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91609⟩, True.intro⟩, step91610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91611⟩, step91612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91613 : Forces 14 118 13 [1,3,0,10,0,5,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91614 : Forces 14 118 13 [1,3,12,10,0,5,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161980 : Forces 14 118 15 [1,3,0,10,12,5,0,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161981 : Forces 14 118 15 [1,3,14,10,12,5,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step181087 : Forces 14 118 17 [1,3,0,10,12,5,14,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181088 : Forces 14 118 17 [1,3,16,10,12,5,14,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181089 : Forces 14 118 17 [1,3,0,10,12,5,14,9,11,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174256 : Forces 14 118 16 [1,3,0,10,12,5,14,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step181087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161982 : Forces 14 118 15 [1,3,0,10,12,5,14,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174256
  decide +kernel

theorem step161983 : Forces 14 118 15 [1,3,0,10,12,5,0,9,11,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step135335 : Forces 14 118 14 [1,3,0,10,12,5,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161982⟩, True.intro⟩, True.intro⟩, step161983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91615 : Forces 14 118 13 [1,3,0,10,12,5,0,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135335
  decide +kernel

theorem step161984 : Forces 14 118 15 [1,3,0,10,0,5,12,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161985 : Forces 14 118 15 [1,3,14,10,0,5,12,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181090 : Forces 14 118 17 [1,3,0,10,14,5,12,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181091 : Forces 14 118 17 [1,3,16,10,14,5,12,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181092 : Forces 14 118 17 [1,3,0,10,14,5,12,9,11,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174257 : Forces 14 118 16 [1,3,0,10,14,5,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step181090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161986 : Forces 14 118 15 [1,3,0,10,14,5,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174257
  decide +kernel

theorem step161987 : Forces 14 118 15 [1,3,0,10,0,5,12,9,11,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step135336 : Forces 14 118 14 [1,3,0,10,0,5,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161985⟩, True.intro⟩, step161986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91616 : Forces 14 118 13 [1,3,0,10,0,5,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135336
  decide +kernel

theorem step91617 : Forces 14 118 13 [1,3,0,10,0,5,0,9,11,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52441 : Forces 14 118 12 [1,3,0,10,0,5,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step91613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91614⟩, True.intro⟩, step91615⟩, True.intro⟩, step91616⟩, True.intro⟩, True.intro⟩, step91617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52442 : Forces 14 118 12 [1,3,0,10,0,5,0,9,0,11,7,6,2] [] Required := by
  refine priced 10000 [(1333,p 0xb94941120e61e314824418820c2),(667,p 0xb94941120e61e31481c318818c2)] ?_
  decide +kernel

theorem step28371 : Forces 14 118 11 [1,3,0,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step52437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52438⟩, True.intro⟩, step52439⟩, True.intro⟩, step52440⟩, True.intro⟩, step52441⟩, step52442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28372 : Forces 14 118 11 [1,3,0,0,10,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step28373 : Forces 14 118 11 [1,3,0,0,0,5,10,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step52443 : Forces 14 118 12 [1,3,0,0,0,5,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step52444 : Forces 14 118 12 [1,3,11,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step91618 : Forces 14 118 13 [1,3,0,11,0,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91619 : Forces 14 118 13 [1,3,12,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161988 : Forces 14 118 15 [1,3,0,11,12,5,0,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161989 : Forces 14 118 15 [1,3,14,11,12,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161990 : Forces 14 118 15 [1,3,0,11,12,5,14,9,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step181093 : Forces 14 118 17 [1,3,0,11,12,5,0,9,10,14,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step181094 : Forces 14 118 17 [1,3,16,11,12,5,0,9,10,14,7,6,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step181095 : Forces 14 118 17 [1,3,0,11,12,5,16,9,10,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step174258 : Forces 14 118 16 [1,3,0,11,12,5,0,9,10,14,7,6,2] [] Required := by
  refine splitGap ?_ step181093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161991 : Forces 14 118 15 [1,3,0,11,12,5,0,9,10,14,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174258
  decide +kernel

theorem step135337 : Forces 14 118 14 [1,3,0,11,12,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161990⟩, True.intro⟩, True.intro⟩, step161991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91620 : Forces 14 118 13 [1,3,0,11,12,5,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135337
  decide +kernel

theorem step161992 : Forces 14 118 15 [1,3,0,11,0,5,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161993 : Forces 14 118 15 [1,3,14,11,0,5,12,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step161994 : Forces 14 118 15 [1,3,0,11,14,5,12,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161995 : Forces 14 118 15 [1,3,0,11,0,5,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step135338 : Forces 14 118 14 [1,3,0,11,0,5,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161993⟩, True.intro⟩, step161994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91621 : Forces 14 118 13 [1,3,0,11,0,5,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135338
  decide +kernel

theorem step91622 : Forces 14 118 13 [1,3,0,11,0,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52445 : Forces 14 118 12 [1,3,0,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91619⟩, True.intro⟩, step91620⟩, True.intro⟩, step91621⟩, True.intro⟩, True.intro⟩, step91622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91623 : Forces 14 118 13 [1,3,0,0,11,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91624 : Forces 14 118 13 [1,3,12,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161996 : Forces 14 118 15 [1,3,0,12,11,5,0,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step161997 : Forces 14 118 15 [1,3,14,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step161998 : Forces 14 118 15 [1,3,0,12,11,5,14,9,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step185066 : Forces 14 118 18 [1,3,0,12,11,5,0,9,10,14,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step185067 : Forces 14 118 18 [1,3,17,12,11,5,0,9,10,14,7,6,2] [] Required := by
  refine collision 2 4 9 13 29 ?_
  decide +kernel

theorem step185068 : Forces 14 118 18 [1,3,0,12,11,5,17,9,10,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step181096 : Forces 14 118 17 [1,3,0,12,11,5,0,9,10,14,7,6,2] [] Required := by
  refine splitGap ?_ step185066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174259 : Forces 14 118 16 [1,3,0,12,11,5,0,9,10,14,7,6,2] [] Required := by
  refine advance 4 6 ?_ step181096
  decide +kernel

theorem step161999 : Forces 14 118 15 [1,3,0,12,11,5,0,9,10,14,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174259
  decide +kernel

theorem step135339 : Forces 14 118 14 [1,3,0,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161998⟩, True.intro⟩, True.intro⟩, step161999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91625 : Forces 14 118 13 [1,3,0,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135339
  decide +kernel

theorem step91626 : Forces 14 118 13 [1,3,0,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91627 : Forces 14 118 13 [1,3,0,0,11,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52446 : Forces 14 118 12 [1,3,0,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91624⟩, step91625⟩, True.intro⟩, True.intro⟩, step91626⟩, True.intro⟩, True.intro⟩, step91627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91628 : Forces 14 118 13 [1,3,0,0,0,5,11,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step91629 : Forces 14 118 13 [1,3,12,0,0,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162000 : Forces 14 118 15 [1,3,0,12,0,5,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162001 : Forces 14 118 15 [1,3,14,12,0,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step162002 : Forces 14 118 15 [1,3,0,12,14,5,11,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step162003 : Forces 14 118 15 [1,3,0,12,0,5,11,9,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step135340 : Forces 14 118 14 [1,3,0,12,0,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step162000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162001⟩, True.intro⟩, step162002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91630 : Forces 14 118 13 [1,3,0,12,0,5,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step135340
  decide +kernel

theorem step91631 : Forces 14 118 13 [1,3,0,0,12,5,11,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step91632 : Forces 14 118 13 [1,3,0,0,0,5,11,9,10,12,7,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step52447 : Forces 14 118 12 [1,3,0,0,0,5,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step91628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91629⟩, step91630⟩, step91631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52448 : Forces 14 118 12 [1,3,0,0,0,5,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28374 : Forces 14 118 11 [1,3,0,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step52443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52444⟩, step52445⟩, step52446⟩, True.intro⟩, step52447⟩, True.intro⟩, True.intro⟩, step52448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28375 : Forces 14 118 11 [1,3,0,0,0,5,0,9,0,10,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14965 : Forces 14 118 10 [1,3,0,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step28369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28370⟩, step28371⟩, step28372⟩, True.intro⟩, step28373⟩, True.intro⟩, step28374⟩, step28375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
