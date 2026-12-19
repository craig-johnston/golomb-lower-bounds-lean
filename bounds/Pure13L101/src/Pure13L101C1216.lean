import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step138189 : Forces 13 101 11 [1,4,0,0,0,3,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step215286 : Forces 13 101 12 [1,4,10,0,0,3,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step308078 : Forces 13 101 13 [1,4,10,11,0,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308079 : Forces 13 101 13 [1,4,10,11,12,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308080 : Forces 13 101 13 [1,4,10,11,0,3,12,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step308081 : Forces 13 101 13 [1,4,10,11,0,3,0,9,7,12,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step215287 : Forces 13 101 12 [1,4,10,11,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308079⟩, True.intro⟩, step308080⟩, True.intro⟩, True.intro⟩, step308081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215288 : Forces 13 101 12 [1,4,10,0,11,3,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215289 : Forces 13 101 12 [1,4,10,0,0,3,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step215290 : Forces 13 101 12 [1,4,10,0,0,3,0,9,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x111ce61a58841842082102),(2857,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step138190 : Forces 13 101 11 [1,4,10,0,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step215286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215287⟩, step215288⟩, True.intro⟩, step215289⟩, True.intro⟩, True.intro⟩, step215290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215291 : Forces 13 101 12 [1,4,0,10,0,3,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215292 : Forces 13 101 12 [1,4,11,10,0,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308082 : Forces 13 101 13 [1,4,0,10,11,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step308083 : Forces 13 101 13 [1,4,12,10,11,3,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step308084 : Forces 13 101 13 [1,4,0,10,11,3,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step380474 : Forces 13 101 14 [1,4,0,10,11,3,0,9,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380475 : Forces 13 101 14 [1,4,13,10,11,3,0,9,7,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380476 : Forces 13 101 14 [1,4,0,10,11,3,13,9,7,12,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step308085 : Forces 13 101 13 [1,4,0,10,11,3,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step380474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215293 : Forces 13 101 12 [1,4,0,10,11,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308084⟩, True.intro⟩, True.intro⟩, step308085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308086 : Forces 13 101 13 [1,4,0,10,0,3,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308087 : Forces 13 101 13 [1,4,12,10,0,3,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step380477 : Forces 13 101 14 [1,4,0,10,12,3,11,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380478 : Forces 13 101 14 [1,4,13,10,12,3,11,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step380479 : Forces 13 101 14 [1,4,0,10,12,3,11,9,7,13,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step308088 : Forces 13 101 13 [1,4,0,10,12,3,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step380477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308089 : Forces 13 101 13 [1,4,0,10,0,3,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step215294 : Forces 13 101 12 [1,4,0,10,0,3,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308087⟩, True.intro⟩, step308088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308090 : Forces 13 101 13 [1,4,0,10,0,3,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308091 : Forces 13 101 13 [1,4,12,10,0,3,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step380480 : Forces 13 101 14 [1,4,0,10,12,3,0,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step380481 : Forces 13 101 14 [1,4,13,10,12,3,0,9,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380482 : Forces 13 101 14 [1,4,0,10,12,3,13,9,7,11,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step308092 : Forces 13 101 13 [1,4,0,10,12,3,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step380480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308093 : Forces 13 101 13 [1,4,0,10,0,3,12,9,7,11,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step215295 : Forces 13 101 12 [1,4,0,10,0,3,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step308090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308091⟩, True.intro⟩, step308092⟩, True.intro⟩, step308093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138191 : Forces 13 101 11 [1,4,0,10,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step215291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215292⟩, True.intro⟩, step215293⟩, True.intro⟩, step215294⟩, True.intro⟩, True.intro⟩, step215295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215296 : Forces 13 101 12 [1,4,0,0,10,3,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step215297 : Forces 13 101 12 [1,4,11,0,10,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308094 : Forces 13 101 13 [1,4,0,11,10,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step308095 : Forces 13 101 13 [1,4,12,11,10,3,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step308096 : Forces 13 101 13 [1,4,0,11,10,3,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step420129 : Forces 13 101 15 [1,4,0,11,10,3,0,9,7,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420130 : Forces 13 101 15 [1,4,14,11,10,3,0,9,7,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step420131 : Forces 13 101 15 [1,4,0,11,10,3,14,9,7,12,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step380483 : Forces 13 101 14 [1,4,0,11,10,3,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step420129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308097 : Forces 13 101 13 [1,4,0,11,10,3,0,9,7,12,6,2] [] Required := by
  refine advance 4 6 ?_ step380483
  decide +kernel

theorem step215298 : Forces 13 101 12 [1,4,0,11,10,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308096⟩, True.intro⟩, True.intro⟩, step308097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308098 : Forces 13 101 13 [1,4,0,0,10,3,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step308099 : Forces 13 101 13 [1,4,12,0,10,3,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step439307 : Forces 13 101 16 [1,4,0,12,10,3,11,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439308 : Forces 13 101 16 [1,4,15,12,10,3,11,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step439309 : Forces 13 101 16 [1,4,0,12,10,3,11,9,7,15,6,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step420132 : Forces 13 101 15 [1,4,0,12,10,3,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step439307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380484 : Forces 13 101 14 [1,4,0,12,10,3,11,9,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420132
  decide +kernel

theorem step308100 : Forces 13 101 13 [1,4,0,12,10,3,11,9,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380484
  decide +kernel

theorem step308101 : Forces 13 101 13 [1,4,0,0,10,3,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step215299 : Forces 13 101 12 [1,4,0,0,10,3,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308099⟩, step308100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308102 : Forces 13 101 13 [1,4,0,0,10,3,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step308103 : Forces 13 101 13 [1,4,12,0,10,3,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step420133 : Forces 13 101 15 [1,4,0,12,10,3,0,9,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420134 : Forces 13 101 15 [1,4,14,12,10,3,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420135 : Forces 13 101 15 [1,4,0,12,10,3,14,9,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step380485 : Forces 13 101 14 [1,4,0,12,10,3,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step420133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308104 : Forces 13 101 13 [1,4,0,12,10,3,0,9,7,11,6,2] [] Required := by
  refine advance 4 6 ?_ step380485
  decide +kernel

theorem step308105 : Forces 13 101 13 [1,4,0,0,10,3,12,9,7,11,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step215300 : Forces 13 101 12 [1,4,0,0,10,3,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step308102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308103⟩, step308104⟩, True.intro⟩, True.intro⟩, step308105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138192 : Forces 13 101 11 [1,4,0,0,10,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step215296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215297⟩, step215298⟩, True.intro⟩, True.intro⟩, step215299⟩, True.intro⟩, True.intro⟩, step215300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215301 : Forces 13 101 12 [1,4,0,0,0,3,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step215302 : Forces 13 101 12 [1,4,11,0,0,3,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308106 : Forces 13 101 13 [1,4,0,11,0,3,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308107 : Forces 13 101 13 [1,4,12,11,0,3,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step308108 : Forces 13 101 13 [1,4,0,11,12,3,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step308109 : Forces 13 101 13 [1,4,0,11,0,3,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step215303 : Forces 13 101 12 [1,4,0,11,0,3,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308107⟩, True.intro⟩, step308108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308110 : Forces 13 101 13 [1,4,0,0,11,3,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step308111 : Forces 13 101 13 [1,4,12,0,11,3,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step308112 : Forces 13 101 13 [1,4,0,12,11,3,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step308113 : Forces 13 101 13 [1,4,0,0,11,3,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step215304 : Forces 13 101 12 [1,4,0,0,11,3,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step308110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308111⟩, step308112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215305 : Forces 13 101 12 [1,4,0,0,0,3,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step138193 : Forces 13 101 11 [1,4,0,0,0,3,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step215301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215302⟩, step215303⟩, step215304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138194 : Forces 13 101 11 [1,4,0,0,0,3,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step77885 : Forces 13 101 10 [1,4,0,0,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step138189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138190⟩, step138191⟩, step138192⟩, True.intro⟩, step138193⟩, True.intro⟩, True.intro⟩, step138194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138195 : Forces 13 101 11 [1,4,0,0,0,3,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138196 : Forces 13 101 11 [1,4,10,0,0,3,0,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step215306 : Forces 13 101 12 [1,4,0,10,0,3,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215307 : Forces 13 101 12 [1,4,11,10,0,3,0,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step215308 : Forces 13 101 12 [1,4,0,10,11,3,0,0,7,9,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step308114 : Forces 13 101 13 [1,4,0,10,0,3,11,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308115 : Forces 13 101 13 [1,4,12,10,0,3,11,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308116 : Forces 13 101 13 [1,4,0,10,12,3,11,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308117 : Forces 13 101 13 [1,4,0,10,0,3,11,12,7,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215309 : Forces 13 101 12 [1,4,0,10,0,3,11,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step308114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308115⟩, True.intro⟩, step308116⟩, True.intro⟩, True.intro⟩, step308117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308118 : Forces 13 101 13 [1,4,0,10,0,3,0,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308119 : Forces 13 101 13 [1,4,12,10,0,3,0,11,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308120 : Forces 13 101 13 [1,4,0,10,12,3,0,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308121 : Forces 13 101 13 [1,4,0,10,0,3,12,11,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215310 : Forces 13 101 12 [1,4,0,10,0,3,0,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step308118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308119⟩, True.intro⟩, step308120⟩, True.intro⟩, step308121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138197 : Forces 13 101 11 [1,4,0,10,0,3,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step215306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215307⟩, True.intro⟩, step215308⟩, True.intro⟩, step215309⟩, step215310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138198 : Forces 13 101 11 [1,4,0,0,10,3,0,0,7,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step215311 : Forces 13 101 12 [1,4,0,0,0,3,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215312 : Forces 13 101 12 [1,4,11,0,0,3,10,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step308122 : Forces 13 101 13 [1,4,0,11,0,3,10,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308123 : Forces 13 101 13 [1,4,12,11,0,3,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308124 : Forces 13 101 13 [1,4,0,11,12,3,10,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308125 : Forces 13 101 13 [1,4,0,11,0,3,10,12,7,9,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step215313 : Forces 13 101 12 [1,4,0,11,0,3,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step308122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308123⟩, True.intro⟩, step308124⟩, True.intro⟩, True.intro⟩, step308125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215314 : Forces 13 101 12 [1,4,0,0,11,3,10,0,7,9,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step215315 : Forces 13 101 12 [1,4,0,0,0,3,10,11,7,9,6,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step138199 : Forces 13 101 11 [1,4,0,0,0,3,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step215311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215312⟩, step215313⟩, step215314⟩, True.intro⟩, True.intro⟩, step215315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138200 : Forces 13 101 11 [1,4,0,0,0,3,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step77886 : Forces 13 101 10 [1,4,0,0,0,3,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step138195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138196⟩, step138197⟩, step138198⟩, True.intro⟩, step138199⟩, step138200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77887 : Forces 13 101 10 [1,4,0,0,0,3,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step77888 : Forces 13 101 10 [1,4,9,0,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step138201 : Forces 13 101 11 [1,4,0,9,0,3,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138202 : Forces 13 101 11 [1,4,10,9,0,3,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138203 : Forces 13 101 11 [1,4,0,9,10,3,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138204 : Forces 13 101 11 [1,4,0,9,0,3,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step215316 : Forces 13 101 12 [1,4,0,9,0,3,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215317 : Forces 13 101 12 [1,4,11,9,0,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step308126 : Forces 13 101 13 [1,4,0,9,11,3,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308127 : Forces 13 101 13 [1,4,12,9,11,3,0,10,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x29291e39cc)] ?_
  decide +kernel

theorem step308128 : Forces 13 101 13 [1,4,0,9,11,3,12,10,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step447087 : Forces 13 101 17 [1,4,0,9,11,3,0,10,12,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447088 : Forces 13 101 17 [1,4,16,9,11,3,0,10,12,7,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step447089 : Forces 13 101 17 [1,4,0,9,11,3,16,10,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step439310 : Forces 13 101 16 [1,4,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step447087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420136 : Forces 13 101 15 [1,4,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439310
  decide +kernel

theorem step380486 : Forces 13 101 14 [1,4,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine advance 4 6 ?_ step420136
  decide +kernel

theorem step308129 : Forces 13 101 13 [1,4,0,9,11,3,0,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380486
  decide +kernel

theorem step215318 : Forces 13 101 12 [1,4,0,9,11,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step308126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308128⟩, True.intro⟩, step308129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308130 : Forces 13 101 13 [1,4,0,9,0,3,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308131 : Forces 13 101 13 [1,4,12,9,0,3,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step308132 : Forces 13 101 13 [1,4,0,9,12,3,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step447090 : Forces 13 101 17 [1,4,0,9,0,3,11,10,12,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447091 : Forces 13 101 17 [1,4,16,9,0,3,11,10,12,7,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step447092 : Forces 13 101 17 [1,4,0,9,16,3,11,10,12,7,6,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step439311 : Forces 13 101 16 [1,4,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step447090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447091⟩, True.intro⟩, step447092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420137 : Forces 13 101 15 [1,4,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439311
  decide +kernel

theorem step380487 : Forces 13 101 14 [1,4,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine advance 5 7 ?_ step420137
  decide +kernel

theorem step308133 : Forces 13 101 13 [1,4,0,9,0,3,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380487
  decide +kernel

theorem step215319 : Forces 13 101 12 [1,4,0,9,0,3,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step308130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308131⟩, True.intro⟩, step308132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308134 : Forces 13 101 13 [1,4,0,9,0,3,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308135 : Forces 13 101 13 [1,4,12,9,0,3,0,10,11,7,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step308136 : Forces 13 101 13 [1,4,0,9,12,3,0,10,11,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308137 : Forces 13 101 13 [1,4,0,9,0,3,12,10,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step215320 : Forces 13 101 12 [1,4,0,9,0,3,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step308134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308135⟩, True.intro⟩, step308136⟩, True.intro⟩, step308137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138205 : Forces 13 101 11 [1,4,0,9,0,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step215316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215317⟩, True.intro⟩, step215318⟩, True.intro⟩, step215319⟩, True.intro⟩, step215320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215321 : Forces 13 101 12 [1,4,0,9,0,3,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215322 : Forces 13 101 12 [1,4,11,9,0,3,0,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step215323 : Forces 13 101 12 [1,4,0,9,11,3,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step308138 : Forces 13 101 13 [1,4,0,9,0,3,11,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308139 : Forces 13 101 13 [1,4,12,9,0,3,11,0,10,7,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step308140 : Forces 13 101 13 [1,4,0,9,12,3,11,0,10,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308141 : Forces 13 101 13 [1,4,0,9,0,3,11,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step215324 : Forces 13 101 12 [1,4,0,9,0,3,11,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step308138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308139⟩, True.intro⟩, step308140⟩, True.intro⟩, True.intro⟩, step308141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308142 : Forces 13 101 13 [1,4,0,9,0,3,0,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308143 : Forces 13 101 13 [1,4,12,9,0,3,0,11,10,7,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step308144 : Forces 13 101 13 [1,4,0,9,12,3,0,11,10,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308145 : Forces 13 101 13 [1,4,0,9,0,3,12,11,10,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step215325 : Forces 13 101 12 [1,4,0,9,0,3,0,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step308142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308143⟩, True.intro⟩, step308144⟩, True.intro⟩, step308145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138206 : Forces 13 101 11 [1,4,0,9,0,3,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step215321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215322⟩, True.intro⟩, step215323⟩, True.intro⟩, step215324⟩, step215325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77889 : Forces 13 101 10 [1,4,0,9,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step138201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138202⟩, True.intro⟩, step138203⟩, True.intro⟩, step138204⟩, step138205⟩, step138206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138207 : Forces 13 101 11 [1,4,0,0,9,3,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step138208 : Forces 13 101 11 [1,4,10,0,9,3,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step215326 : Forces 13 101 12 [1,4,0,10,9,3,0,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step215327 : Forces 13 101 12 [1,4,11,10,9,3,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step215328 : Forces 13 101 12 [1,4,0,10,9,3,11,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a421024318818c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step420138 : Forces 13 101 15 [1,4,0,10,9,3,0,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420139 : Forces 13 101 15 [1,4,14,10,9,3,0,11,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step420140 : Forces 13 101 15 [1,4,0,10,9,3,14,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step447093 : Forces 13 101 17 [1,4,0,10,9,3,0,11,14,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447094 : Forces 13 101 17 [1,4,16,10,9,3,0,11,14,7,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step447095 : Forces 13 101 17 [1,4,0,10,9,3,16,11,14,7,6,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step439312 : Forces 13 101 16 [1,4,0,10,9,3,0,11,14,7,6,2] [] Required := by
  refine splitGap ?_ step447093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420141 : Forces 13 101 15 [1,4,0,10,9,3,0,11,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439312
  decide +kernel

theorem step380488 : Forces 13 101 14 [1,4,0,10,9,3,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step420138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420140⟩, True.intro⟩, step420141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308146 : Forces 13 101 13 [1,4,0,10,9,3,0,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380488
  decide +kernel

theorem step215329 : Forces 13 101 12 [1,4,0,10,9,3,0,11,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step308146
  decide +kernel

theorem step215330 : Forces 13 101 12 [1,4,0,10,9,3,0,0,11,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x99e39cc1c318818c2),(1,p 0x113c739818c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step138209 : Forces 13 101 11 [1,4,0,10,9,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step215326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215328⟩, step215329⟩, step215330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138210 : Forces 13 101 11 [1,4,0,0,9,3,10,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step215331 : Forces 13 101 12 [1,4,0,0,9,3,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215332 : Forces 13 101 12 [1,4,11,0,9,3,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step420142 : Forces 13 101 15 [1,4,0,11,9,3,0,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420143 : Forces 13 101 15 [1,4,14,11,9,3,0,10,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x25291e39cc),(1,p 0x4a52)] ?_
  decide +kernel

theorem step420144 : Forces 13 101 15 [1,4,0,11,9,3,14,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step447096 : Forces 13 101 17 [1,4,0,11,9,3,0,10,14,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step447097 : Forces 13 101 17 [1,4,16,11,9,3,0,10,14,7,6,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step447098 : Forces 13 101 17 [1,4,0,11,9,3,16,10,14,7,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439313 : Forces 13 101 16 [1,4,0,11,9,3,0,10,14,7,6,2] [] Required := by
  refine splitGap ?_ step447096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420145 : Forces 13 101 15 [1,4,0,11,9,3,0,10,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439313
  decide +kernel

theorem step380489 : Forces 13 101 14 [1,4,0,11,9,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step420142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420144⟩, True.intro⟩, step420145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308147 : Forces 13 101 13 [1,4,0,11,9,3,0,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380489
  decide +kernel

theorem step215333 : Forces 13 101 12 [1,4,0,11,9,3,0,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step308147
  decide +kernel

theorem step215334 : Forces 13 101 12 [1,4,0,0,9,3,11,10,0,7,6,2] [] Required := by
  refine priced 9 [(2,p 0xa92940d1c318818c2),(1,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step420146 : Forces 13 101 15 [1,4,0,0,9,3,0,10,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step420147 : Forces 13 101 15 [1,4,14,0,9,3,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step420148 : Forces 13 101 15 [1,4,0,14,9,3,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step420149 : Forces 13 101 15 [1,4,0,0,9,3,14,10,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step380490 : Forces 13 101 14 [1,4,0,0,9,3,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step420146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420147⟩, step420148⟩, True.intro⟩, True.intro⟩, step420149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308148 : Forces 13 101 13 [1,4,0,0,9,3,0,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380490
  decide +kernel

theorem step215335 : Forces 13 101 12 [1,4,0,0,9,3,0,10,11,7,6,2] [] Required := by
  refine advance 4 6 ?_ step308148
  decide +kernel

theorem step138211 : Forces 13 101 11 [1,4,0,0,9,3,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step215331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215332⟩, step215333⟩, True.intro⟩, True.intro⟩, step215334⟩, True.intro⟩, step215335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138212 : Forces 13 101 11 [1,4,0,0,9,3,0,0,10,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step77890 : Forces 13 101 10 [1,4,0,0,9,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step138207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138208⟩, step138209⟩, True.intro⟩, True.intro⟩, step138210⟩, step138211⟩, step138212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138213 : Forces 13 101 11 [1,4,0,0,0,3,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step138214 : Forces 13 101 11 [1,4,10,0,0,3,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step215336 : Forces 13 101 12 [1,4,0,10,0,3,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215337 : Forces 13 101 12 [1,4,11,10,0,3,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step215338 : Forces 13 101 12 [1,4,0,10,11,3,9,0,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a421024318818c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step420150 : Forces 13 101 15 [1,4,0,10,0,3,9,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420151 : Forces 13 101 15 [1,4,14,10,0,3,9,11,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x94a4314a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step420152 : Forces 13 101 15 [1,4,0,10,14,3,9,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step447099 : Forces 13 101 17 [1,4,0,10,0,3,9,11,14,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447100 : Forces 13 101 17 [1,4,16,10,0,3,9,11,14,7,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step447101 : Forces 13 101 17 [1,4,0,10,16,3,9,11,14,7,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step439314 : Forces 13 101 16 [1,4,0,10,0,3,9,11,14,7,6,2] [] Required := by
  refine splitGap ?_ step447099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447100⟩, True.intro⟩, step447101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420153 : Forces 13 101 15 [1,4,0,10,0,3,9,11,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439314
  decide +kernel

theorem step380491 : Forces 13 101 14 [1,4,0,10,0,3,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step420150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420151⟩, True.intro⟩, step420152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308149 : Forces 13 101 13 [1,4,0,10,0,3,9,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380491
  decide +kernel

theorem step215339 : Forces 13 101 12 [1,4,0,10,0,3,9,11,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step308149
  decide +kernel

theorem step420154 : Forces 13 101 15 [1,4,0,10,0,3,9,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step420155 : Forces 13 101 15 [1,4,14,10,0,3,9,0,11,7,6,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step420156 : Forces 13 101 15 [1,4,0,10,14,3,9,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step420157 : Forces 13 101 15 [1,4,0,10,0,3,9,14,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step380492 : Forces 13 101 14 [1,4,0,10,0,3,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step420154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420155⟩, True.intro⟩, step420156⟩, True.intro⟩, True.intro⟩, step420157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308150 : Forces 13 101 13 [1,4,0,10,0,3,9,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380492
  decide +kernel

theorem step215340 : Forces 13 101 12 [1,4,0,10,0,3,9,0,11,7,6,2] [] Required := by
  refine advance 5 7 ?_ step308150
  decide +kernel

theorem step138215 : Forces 13 101 11 [1,4,0,10,0,3,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step215336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215337⟩, True.intro⟩, step215338⟩, True.intro⟩, True.intro⟩, step215339⟩, step215340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138216 : Forces 13 101 11 [1,4,0,0,10,3,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step215341 : Forces 13 101 12 [1,4,0,0,0,3,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step215342 : Forces 13 101 12 [1,4,11,0,0,3,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step420158 : Forces 13 101 15 [1,4,0,11,0,3,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420159 : Forces 13 101 15 [1,4,14,11,0,3,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420160 : Forces 13 101 15 [1,4,0,11,14,3,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step447102 : Forces 13 101 17 [1,4,0,11,0,3,9,10,14,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447103 : Forces 13 101 17 [1,4,16,11,0,3,9,10,14,7,6,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step447104 : Forces 13 101 17 [1,4,0,11,16,3,9,10,14,7,6,2] [] Required := by
  refine collision 3 5 8 11 27 ?_
  decide +kernel

theorem step439315 : Forces 13 101 16 [1,4,0,11,0,3,9,10,14,7,6,2] [] Required := by
  refine splitGap ?_ step447102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447103⟩, True.intro⟩, step447104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420161 : Forces 13 101 15 [1,4,0,11,0,3,9,10,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439315
  decide +kernel

theorem step380493 : Forces 13 101 14 [1,4,0,11,0,3,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step420158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420159⟩, True.intro⟩, step420160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308151 : Forces 13 101 13 [1,4,0,11,0,3,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step380493
  decide +kernel

theorem step215343 : Forces 13 101 12 [1,4,0,11,0,3,9,10,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step308151
  decide +kernel

theorem step215344 : Forces 13 101 12 [1,4,0,0,11,3,9,10,0,7,6,2] [] Required := by
  refine priced 9 [(2,p 0xa92940d1c318818c2),(1,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step215345 : Forces 13 101 12 [1,4,0,0,0,3,9,10,11,7,6,2] [] Required := by
  refine priced 10002 [(667,p 0x44f24418820c2),(1333,p 0x3c91c318818c2),(667,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step138217 : Forces 13 101 11 [1,4,0,0,0,3,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step215341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215342⟩, step215343⟩, step215344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138218 : Forces 13 101 11 [1,4,0,0,0,3,9,0,10,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x54941c420c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step77891 : Forces 13 101 10 [1,4,0,0,0,3,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step138213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138214⟩, step138215⟩, step138216⟩, True.intro⟩, True.intro⟩, step138217⟩, step138218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138219 : Forces 13 101 11 [1,4,0,0,0,3,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138220 : Forces 13 101 11 [1,4,10,0,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step215346 : Forces 13 101 12 [1,4,0,10,0,3,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215347 : Forces 13 101 12 [1,4,11,10,0,3,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step308152 : Forces 13 101 13 [1,4,0,10,11,3,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308153 : Forces 13 101 13 [1,4,12,10,11,3,0,9,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x25291e39cc),(1,p 0x4a52)] ?_
  decide +kernel

theorem step308154 : Forces 13 101 13 [1,4,0,10,11,3,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308155 : Forces 13 101 13 [1,4,0,10,11,3,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step215348 : Forces 13 101 12 [1,4,0,10,11,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step308152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308154⟩, True.intro⟩, step308155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308156 : Forces 13 101 13 [1,4,0,10,0,3,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308157 : Forces 13 101 13 [1,4,12,10,0,3,11,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step308158 : Forces 13 101 13 [1,4,0,10,12,3,11,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308159 : Forces 13 101 13 [1,4,0,10,0,3,11,9,12,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215349 : Forces 13 101 12 [1,4,0,10,0,3,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step308156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308157⟩, True.intro⟩, step308158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308160 : Forces 13 101 13 [1,4,0,10,0,3,0,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308161 : Forces 13 101 13 [1,4,12,10,0,3,0,9,11,7,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step308162 : Forces 13 101 13 [1,4,0,10,12,3,0,9,11,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308163 : Forces 13 101 13 [1,4,0,10,0,3,12,9,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step215350 : Forces 13 101 12 [1,4,0,10,0,3,0,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step308160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308161⟩, True.intro⟩, step308162⟩, True.intro⟩, step308163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138221 : Forces 13 101 11 [1,4,0,10,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step215346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215347⟩, True.intro⟩, step215348⟩, True.intro⟩, step215349⟩, True.intro⟩, step215350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138222 : Forces 13 101 11 [1,4,0,0,10,3,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138223 : Forces 13 101 11 [1,4,0,0,0,3,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138224 : Forces 13 101 11 [1,4,0,0,0,3,0,9,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2241cc34d24318818c2)] ?_
  decide +kernel

theorem step77892 : Forces 13 101 10 [1,4,0,0,0,3,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step138219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138220⟩, step138221⟩, step138222⟩, True.intro⟩, step138223⟩, True.intro⟩, step138224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138225 : Forces 13 101 11 [1,4,0,0,0,3,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138226 : Forces 13 101 11 [1,4,10,0,0,3,0,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step215351 : Forces 13 101 12 [1,4,0,10,0,3,0,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215352 : Forces 13 101 12 [1,4,11,10,0,3,0,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step215353 : Forces 13 101 12 [1,4,0,10,11,3,0,0,9,7,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step215354 : Forces 13 101 12 [1,4,0,10,0,3,11,0,9,7,6,2] [] Required := by
  refine priced 10002 [(357,p 0x324a0e25061e314824418820c2),(1072,p 0x2a420e21061e314824418820c2),(1428,p 0x10840629418c6)] ?_
  decide +kernel

theorem step215355 : Forces 13 101 12 [1,4,0,10,0,3,0,11,9,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step138227 : Forces 13 101 11 [1,4,0,10,0,3,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step215351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215352⟩, True.intro⟩, step215353⟩, True.intro⟩, step215354⟩, step215355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138228 : Forces 13 101 11 [1,4,0,0,10,3,0,0,9,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138229 : Forces 13 101 11 [1,4,0,0,0,3,10,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138230 : Forces 13 101 11 [1,4,0,0,0,3,0,10,9,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2241cc34d24318818c2)] ?_
  decide +kernel

theorem step77893 : Forces 13 101 10 [1,4,0,0,0,3,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step138225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138226⟩, step138227⟩, step138228⟩, True.intro⟩, step138229⟩, step138230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36871 : Forces 13 101 9 [1,4,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step77887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77888⟩, step77889⟩, step77890⟩, True.intro⟩, step77891⟩, step77892⟩, step77893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16475 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step36871
  decide +kernel

theorem step2980 : Forces 13 101 6 [1,0,4,0,0,3,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

end Pure13L101
