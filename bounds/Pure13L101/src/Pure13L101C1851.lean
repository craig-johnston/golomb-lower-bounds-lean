import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45578 : Forces 13 101 9 [2,1,0,0,0,7,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45579 : Forces 13 101 9 [2,1,8,0,0,7,0,0,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157345 : Forces 13 101 11 [2,1,0,8,0,7,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157346 : Forces 13 101 11 [2,1,10,8,0,7,0,0,6,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step240017 : Forces 13 101 12 [2,1,0,8,10,7,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240018 : Forces 13 101 12 [2,1,11,8,10,7,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step240019 : Forces 13 101 12 [2,1,0,8,10,7,11,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step240020 : Forces 13 101 12 [2,1,0,8,10,7,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240021 : Forces 13 101 12 [2,1,0,8,10,7,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157347 : Forces 13 101 11 [2,1,0,8,10,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240019⟩, step240020⟩, True.intro⟩, step240021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240022 : Forces 13 101 12 [2,1,0,8,0,7,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240023 : Forces 13 101 12 [2,1,11,8,0,7,10,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step335449 : Forces 13 101 13 [2,1,0,8,11,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335450 : Forces 13 101 13 [2,1,12,8,11,7,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step335451 : Forces 13 101 13 [2,1,0,8,11,7,10,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335452 : Forces 13 101 13 [2,1,0,8,11,7,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step240024 : Forces 13 101 12 [2,1,0,8,11,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335451⟩, True.intro⟩, step335452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240025 : Forces 13 101 12 [2,1,0,8,0,7,10,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240026 : Forces 13 101 12 [2,1,0,8,0,7,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157348 : Forces 13 101 11 [2,1,0,8,0,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240023⟩, True.intro⟩, step240024⟩, True.intro⟩, True.intro⟩, step240025⟩, True.intro⟩, step240026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240027 : Forces 13 101 12 [2,1,0,8,0,7,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240028 : Forces 13 101 12 [2,1,11,8,0,7,0,10,6,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step335453 : Forces 13 101 13 [2,1,0,8,11,7,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335454 : Forces 13 101 13 [2,1,12,8,11,7,0,10,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step335455 : Forces 13 101 13 [2,1,0,8,11,7,12,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335456 : Forces 13 101 13 [2,1,0,8,11,7,0,10,6,12,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step240029 : Forces 13 101 12 [2,1,0,8,11,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335455⟩, True.intro⟩, True.intro⟩, step335456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335457 : Forces 13 101 13 [2,1,0,8,0,7,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335458 : Forces 13 101 13 [2,1,12,8,0,7,11,10,6,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step335459 : Forces 13 101 13 [2,1,0,8,12,7,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335460 : Forces 13 101 13 [2,1,0,8,0,7,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step240030 : Forces 13 101 12 [2,1,0,8,0,7,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335458⟩, True.intro⟩, step335459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240031 : Forces 13 101 12 [2,1,0,8,0,7,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157349 : Forces 13 101 11 [2,1,0,8,0,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240028⟩, True.intro⟩, step240029⟩, True.intro⟩, step240030⟩, True.intro⟩, True.intro⟩, step240031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157350 : Forces 13 101 11 [2,1,0,8,0,7,0,0,6,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step93740 : Forces 13 101 10 [2,1,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157346⟩, True.intro⟩, step157347⟩, True.intro⟩, step157348⟩, step157349⟩, True.intro⟩, step157350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45580 : Forces 13 101 9 [2,1,0,8,0,7,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93740
  decide +kernel

theorem step157351 : Forces 13 101 11 [2,1,0,0,8,7,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157352 : Forces 13 101 11 [2,1,10,0,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step240032 : Forces 13 101 12 [2,1,0,10,8,7,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step240033 : Forces 13 101 12 [2,1,11,10,8,7,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step240034 : Forces 13 101 12 [2,1,0,10,8,7,11,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335461 : Forces 13 101 13 [2,1,0,10,8,7,0,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335462 : Forces 13 101 13 [2,1,12,10,8,7,0,11,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396985 : Forces 13 101 14 [2,1,0,10,8,7,12,11,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396986 : Forces 13 101 14 [2,1,13,10,8,7,12,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step396987 : Forces 13 101 14 [2,1,0,10,8,7,12,11,6,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step335463 : Forces 13 101 13 [2,1,0,10,8,7,12,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step396985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335464 : Forces 13 101 13 [2,1,0,10,8,7,0,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step240035 : Forces 13 101 12 [2,1,0,10,8,7,0,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335463⟩, True.intro⟩, True.intro⟩, step335464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335465 : Forces 13 101 13 [2,1,0,10,8,7,0,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step335466 : Forces 13 101 13 [2,1,12,10,8,7,0,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step396988 : Forces 13 101 14 [2,1,0,10,8,7,12,0,6,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396989 : Forces 13 101 14 [2,1,13,10,8,7,12,0,6,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396990 : Forces 13 101 14 [2,1,0,10,8,7,12,13,6,11,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step335467 : Forces 13 101 13 [2,1,0,10,8,7,12,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step396988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335468 : Forces 13 101 13 [2,1,0,10,8,7,0,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step240036 : Forces 13 101 12 [2,1,0,10,8,7,0,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335467⟩, step335468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157353 : Forces 13 101 11 [2,1,0,10,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240034⟩, step240035⟩, True.intro⟩, step240036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240037 : Forces 13 101 12 [2,1,0,0,8,7,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240038 : Forces 13 101 12 [2,1,11,0,8,7,10,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step335469 : Forces 13 101 13 [2,1,0,11,8,7,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335470 : Forces 13 101 13 [2,1,12,11,8,7,10,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396991 : Forces 13 101 14 [2,1,0,11,8,7,10,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396992 : Forces 13 101 14 [2,1,13,11,8,7,10,12,6,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step396993 : Forces 13 101 14 [2,1,0,11,8,7,10,12,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step335471 : Forces 13 101 13 [2,1,0,11,8,7,10,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335472 : Forces 13 101 13 [2,1,0,11,8,7,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step240039 : Forces 13 101 12 [2,1,0,11,8,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335471⟩, True.intro⟩, step335472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240040 : Forces 13 101 12 [2,1,0,0,8,7,10,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step240041 : Forces 13 101 12 [2,1,0,0,8,7,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157354 : Forces 13 101 11 [2,1,0,0,8,7,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240038⟩, step240039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240040⟩, True.intro⟩, step240041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240042 : Forces 13 101 12 [2,1,0,0,8,7,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240043 : Forces 13 101 12 [2,1,11,0,8,7,0,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step335473 : Forces 13 101 13 [2,1,0,11,8,7,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335474 : Forces 13 101 13 [2,1,12,11,8,7,0,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335475 : Forces 13 101 13 [2,1,0,11,8,7,12,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396994 : Forces 13 101 14 [2,1,0,11,8,7,0,10,6,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396995 : Forces 13 101 14 [2,1,13,11,8,7,0,10,6,12,5,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step396996 : Forces 13 101 14 [2,1,0,11,8,7,13,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step335476 : Forces 13 101 13 [2,1,0,11,8,7,0,10,6,12,5,4] [] Required := by
  refine splitGap ?_ step396994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240044 : Forces 13 101 12 [2,1,0,11,8,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335475⟩, True.intro⟩, True.intro⟩, step335476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335477 : Forces 13 101 13 [2,1,0,0,8,7,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335478 : Forces 13 101 13 [2,1,12,0,8,7,11,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335479 : Forces 13 101 13 [2,1,0,12,8,7,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335480 : Forces 13 101 13 [2,1,0,0,8,7,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step240045 : Forces 13 101 12 [2,1,0,0,8,7,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335478⟩, step335479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240046 : Forces 13 101 12 [2,1,0,0,8,7,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157355 : Forces 13 101 11 [2,1,0,0,8,7,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240043⟩, step240044⟩, True.intro⟩, True.intro⟩, step240045⟩, True.intro⟩, True.intro⟩, step240046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157356 : Forces 13 101 11 [2,1,0,0,8,7,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93741 : Forces 13 101 10 [2,1,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157352⟩, step157353⟩, True.intro⟩, True.intro⟩, step157354⟩, step157355⟩, True.intro⟩, step157356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45581 : Forces 13 101 9 [2,1,0,0,8,7,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93741
  decide +kernel

theorem step157357 : Forces 13 101 11 [2,1,0,0,0,7,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157358 : Forces 13 101 11 [2,1,10,0,0,7,8,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step240047 : Forces 13 101 12 [2,1,0,10,0,7,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240048 : Forces 13 101 12 [2,1,11,10,0,7,8,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step335481 : Forces 13 101 13 [2,1,0,10,11,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335482 : Forces 13 101 13 [2,1,12,10,11,7,8,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step335483 : Forces 13 101 13 [2,1,0,10,11,7,8,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335484 : Forces 13 101 13 [2,1,0,10,11,7,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240049 : Forces 13 101 12 [2,1,0,10,11,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335483⟩, True.intro⟩, step335484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335485 : Forces 13 101 13 [2,1,0,10,0,7,8,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335486 : Forces 13 101 13 [2,1,12,10,0,7,8,11,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step335487 : Forces 13 101 13 [2,1,0,10,12,7,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335488 : Forces 13 101 13 [2,1,0,10,0,7,8,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step240050 : Forces 13 101 12 [2,1,0,10,0,7,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335486⟩, True.intro⟩, step335487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240051 : Forces 13 101 12 [2,1,0,10,0,7,8,0,6,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157359 : Forces 13 101 11 [2,1,0,10,0,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240048⟩, True.intro⟩, step240049⟩, True.intro⟩, True.intro⟩, step240050⟩, True.intro⟩, step240051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240052 : Forces 13 101 12 [2,1,0,0,10,7,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240053 : Forces 13 101 12 [2,1,11,0,10,7,8,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step335489 : Forces 13 101 13 [2,1,0,11,10,7,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335490 : Forces 13 101 13 [2,1,12,11,10,7,8,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396997 : Forces 13 101 14 [2,1,0,11,10,7,8,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396998 : Forces 13 101 14 [2,1,13,11,10,7,8,12,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step396999 : Forces 13 101 14 [2,1,0,11,10,7,8,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step335491 : Forces 13 101 13 [2,1,0,11,10,7,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335492 : Forces 13 101 13 [2,1,0,11,10,7,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240054 : Forces 13 101 12 [2,1,0,11,10,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335491⟩, True.intro⟩, step335492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240055 : Forces 13 101 12 [2,1,0,0,10,7,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240056 : Forces 13 101 12 [2,1,0,0,10,7,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157360 : Forces 13 101 11 [2,1,0,0,10,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step240052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240053⟩, step240054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240055⟩, True.intro⟩, step240056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240057 : Forces 13 101 12 [2,1,0,0,0,7,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240058 : Forces 13 101 12 [2,1,11,0,0,7,8,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step335493 : Forces 13 101 13 [2,1,0,11,0,7,8,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335494 : Forces 13 101 13 [2,1,12,11,0,7,8,10,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step397000 : Forces 13 101 14 [2,1,0,11,12,7,8,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397001 : Forces 13 101 14 [2,1,13,11,12,7,8,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397002 : Forces 13 101 14 [2,1,0,11,12,7,8,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step335495 : Forces 13 101 13 [2,1,0,11,12,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step397000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335496 : Forces 13 101 13 [2,1,0,11,0,7,8,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step240059 : Forces 13 101 12 [2,1,0,11,0,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335494⟩, True.intro⟩, step335495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240060 : Forces 13 101 12 [2,1,0,0,11,7,8,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240061 : Forces 13 101 12 [2,1,0,0,0,7,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157361 : Forces 13 101 11 [2,1,0,0,0,7,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step240057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240058⟩, step240059⟩, step240060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157362 : Forces 13 101 11 [2,1,0,0,0,7,8,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93742 : Forces 13 101 10 [2,1,0,0,0,7,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157358⟩, step157359⟩, step157360⟩, True.intro⟩, True.intro⟩, step157361⟩, True.intro⟩, step157362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45582 : Forces 13 101 9 [2,1,0,0,0,7,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93742
  decide +kernel

theorem step157363 : Forces 13 101 11 [2,1,0,0,0,7,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157364 : Forces 13 101 11 [2,1,10,0,0,7,0,8,6,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x19314916a41324e61e68841842082102),(2,p 0x5a941ce71a2108),(4,p 0x1ce7162108)] ?_
  decide +kernel

theorem step240062 : Forces 13 101 12 [2,1,0,10,0,7,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240063 : Forces 13 101 12 [2,1,11,10,0,7,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335497 : Forces 13 101 13 [2,1,0,10,11,7,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335498 : Forces 13 101 13 [2,1,12,10,11,7,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step397003 : Forces 13 101 14 [2,1,0,10,11,7,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397004 : Forces 13 101 14 [2,1,13,10,11,7,12,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397005 : Forces 13 101 14 [2,1,0,10,11,7,12,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step335499 : Forces 13 101 13 [2,1,0,10,11,7,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335500 : Forces 13 101 13 [2,1,0,10,11,7,0,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240064 : Forces 13 101 12 [2,1,0,10,11,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335499⟩, True.intro⟩, True.intro⟩, step335500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335501 : Forces 13 101 13 [2,1,0,10,0,7,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335502 : Forces 13 101 13 [2,1,12,10,0,7,11,8,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step335503 : Forces 13 101 13 [2,1,0,10,12,7,11,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335504 : Forces 13 101 13 [2,1,0,10,0,7,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step240065 : Forces 13 101 12 [2,1,0,10,0,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335502⟩, True.intro⟩, step335503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240066 : Forces 13 101 12 [2,1,0,10,0,7,0,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157365 : Forces 13 101 11 [2,1,0,10,0,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240063⟩, True.intro⟩, step240064⟩, True.intro⟩, step240065⟩, True.intro⟩, True.intro⟩, step240066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240067 : Forces 13 101 12 [2,1,0,0,10,7,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240068 : Forces 13 101 12 [2,1,11,0,10,7,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335505 : Forces 13 101 13 [2,1,0,11,10,7,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335506 : Forces 13 101 13 [2,1,12,11,10,7,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step397006 : Forces 13 101 14 [2,1,0,11,10,7,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397007 : Forces 13 101 14 [2,1,13,11,10,7,12,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397008 : Forces 13 101 14 [2,1,0,11,10,7,12,8,6,13,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step335507 : Forces 13 101 13 [2,1,0,11,10,7,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335508 : Forces 13 101 13 [2,1,0,11,10,7,0,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step240069 : Forces 13 101 12 [2,1,0,11,10,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335507⟩, True.intro⟩, True.intro⟩, step335508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335509 : Forces 13 101 13 [2,1,0,0,10,7,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335510 : Forces 13 101 13 [2,1,12,0,10,7,11,8,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step397009 : Forces 13 101 14 [2,1,0,12,10,7,11,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397010 : Forces 13 101 14 [2,1,13,12,10,7,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397011 : Forces 13 101 14 [2,1,0,12,10,7,11,8,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step335511 : Forces 13 101 13 [2,1,0,12,10,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335512 : Forces 13 101 13 [2,1,0,0,10,7,11,8,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step240070 : Forces 13 101 12 [2,1,0,0,10,7,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335510⟩, step335511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240071 : Forces 13 101 12 [2,1,0,0,10,7,0,8,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157366 : Forces 13 101 11 [2,1,0,0,10,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240068⟩, step240069⟩, True.intro⟩, True.intro⟩, step240070⟩, True.intro⟩, True.intro⟩, step240071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240072 : Forces 13 101 12 [2,1,0,0,0,7,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240073 : Forces 13 101 12 [2,1,11,0,0,7,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335513 : Forces 13 101 13 [2,1,0,11,0,7,10,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335514 : Forces 13 101 13 [2,1,12,11,0,7,10,8,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step397012 : Forces 13 101 14 [2,1,0,11,12,7,10,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397013 : Forces 13 101 14 [2,1,13,11,12,7,10,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397014 : Forces 13 101 14 [2,1,0,11,12,7,10,8,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step335515 : Forces 13 101 13 [2,1,0,11,12,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step397012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335516 : Forces 13 101 13 [2,1,0,11,0,7,10,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step240074 : Forces 13 101 12 [2,1,0,11,0,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335514⟩, True.intro⟩, step335515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240075 : Forces 13 101 12 [2,1,0,0,11,7,10,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step240076 : Forces 13 101 12 [2,1,0,0,0,7,10,8,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157367 : Forces 13 101 11 [2,1,0,0,0,7,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step240072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240073⟩, step240074⟩, step240075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157368 : Forces 13 101 11 [2,1,0,0,0,7,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93743 : Forces 13 101 10 [2,1,0,0,0,7,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step157363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157364⟩, step157365⟩, step157366⟩, True.intro⟩, step157367⟩, True.intro⟩, True.intro⟩, step157368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45583 : Forces 13 101 9 [2,1,0,0,0,7,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93743
  decide +kernel

theorem step45584 : Forces 13 101 9 [2,1,0,0,0,7,0,0,6,8,5,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20076 : Forces 13 101 8 [2,1,0,0,0,7,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step45578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45579⟩, step45580⟩, step45581⟩, True.intro⟩, step45582⟩, step45583⟩, True.intro⟩, step45584⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
