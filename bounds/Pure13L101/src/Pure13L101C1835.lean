import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45466 : Forces 13 101 9 [2,1,0,0,0,6,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45467 : Forces 13 101 9 [2,1,8,0,0,6,0,0,7,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156931 : Forces 13 101 11 [2,1,0,8,0,6,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156932 : Forces 13 101 11 [2,1,10,8,0,6,0,0,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step239054 : Forces 13 101 12 [2,1,0,8,10,6,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239055 : Forces 13 101 12 [2,1,11,8,10,6,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step334456 : Forces 13 101 13 [2,1,0,8,10,6,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334457 : Forces 13 101 13 [2,1,12,8,10,6,11,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step396583 : Forces 13 101 14 [2,1,0,8,10,6,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396584 : Forces 13 101 14 [2,1,13,8,10,6,11,12,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step396585 : Forces 13 101 14 [2,1,0,8,10,6,11,12,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step334458 : Forces 13 101 13 [2,1,0,8,10,6,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334459 : Forces 13 101 13 [2,1,0,8,10,6,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239056 : Forces 13 101 12 [2,1,0,8,10,6,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334458⟩, True.intro⟩, step334459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239057 : Forces 13 101 12 [2,1,0,8,10,6,0,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239058 : Forces 13 101 12 [2,1,0,8,10,6,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156933 : Forces 13 101 11 [2,1,0,8,10,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239056⟩, step239057⟩, True.intro⟩, step239058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239059 : Forces 13 101 12 [2,1,0,8,0,6,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239060 : Forces 13 101 12 [2,1,11,8,0,6,10,0,7,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334460 : Forces 13 101 13 [2,1,0,8,11,6,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334461 : Forces 13 101 13 [2,1,12,8,11,6,10,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step334462 : Forces 13 101 13 [2,1,0,8,11,6,10,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334463 : Forces 13 101 13 [2,1,0,8,11,6,10,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239061 : Forces 13 101 12 [2,1,0,8,11,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334462⟩, True.intro⟩, step334463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334464 : Forces 13 101 13 [2,1,0,8,0,6,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334465 : Forces 13 101 13 [2,1,12,8,0,6,10,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step334466 : Forces 13 101 13 [2,1,0,8,12,6,10,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334467 : Forces 13 101 13 [2,1,0,8,0,6,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239062 : Forces 13 101 12 [2,1,0,8,0,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334465⟩, True.intro⟩, step334466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239063 : Forces 13 101 12 [2,1,0,8,0,6,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156934 : Forces 13 101 11 [2,1,0,8,0,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239060⟩, True.intro⟩, step239061⟩, True.intro⟩, True.intro⟩, step239062⟩, True.intro⟩, step239063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239064 : Forces 13 101 12 [2,1,0,8,0,6,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239065 : Forces 13 101 12 [2,1,11,8,0,6,0,10,7,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step239066 : Forces 13 101 12 [2,1,0,8,11,6,0,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step239067 : Forces 13 101 12 [2,1,0,8,0,6,11,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239068 : Forces 13 101 12 [2,1,0,8,0,6,0,10,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156935 : Forces 13 101 11 [2,1,0,8,0,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239065⟩, True.intro⟩, step239066⟩, True.intro⟩, step239067⟩, True.intro⟩, True.intro⟩, step239068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156936 : Forces 13 101 11 [2,1,0,8,0,6,0,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step93671 : Forces 13 101 10 [2,1,0,8,0,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156932⟩, True.intro⟩, step156933⟩, True.intro⟩, step156934⟩, step156935⟩, True.intro⟩, step156936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45468 : Forces 13 101 9 [2,1,0,8,0,6,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93671
  decide +kernel

theorem step156937 : Forces 13 101 11 [2,1,0,0,8,6,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step156938 : Forces 13 101 11 [2,1,10,0,8,6,0,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step239069 : Forces 13 101 12 [2,1,0,10,8,6,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239070 : Forces 13 101 12 [2,1,11,10,8,6,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334468 : Forces 13 101 13 [2,1,0,10,8,6,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334469 : Forces 13 101 13 [2,1,12,10,8,6,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step396586 : Forces 13 101 14 [2,1,0,10,8,6,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396587 : Forces 13 101 14 [2,1,13,10,8,6,11,12,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step396588 : Forces 13 101 14 [2,1,0,10,8,6,11,12,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step334470 : Forces 13 101 13 [2,1,0,10,8,6,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step396586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334471 : Forces 13 101 13 [2,1,0,10,8,6,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239071 : Forces 13 101 12 [2,1,0,10,8,6,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334470⟩, True.intro⟩, step334471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239072 : Forces 13 101 12 [2,1,0,10,8,6,0,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239073 : Forces 13 101 12 [2,1,0,10,8,6,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step156939 : Forces 13 101 11 [2,1,0,10,8,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239071⟩, step239072⟩, True.intro⟩, step239073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239074 : Forces 13 101 12 [2,1,0,0,8,6,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239075 : Forces 13 101 12 [2,1,11,0,8,6,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334472 : Forces 13 101 13 [2,1,0,11,8,6,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334473 : Forces 13 101 13 [2,1,12,11,8,6,10,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step334474 : Forces 13 101 13 [2,1,0,11,8,6,10,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334475 : Forces 13 101 13 [2,1,0,11,8,6,10,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step239076 : Forces 13 101 12 [2,1,0,11,8,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334474⟩, True.intro⟩, step334475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334476 : Forces 13 101 13 [2,1,0,0,8,6,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334477 : Forces 13 101 13 [2,1,12,0,8,6,10,11,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step396589 : Forces 13 101 14 [2,1,0,12,8,6,10,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396590 : Forces 13 101 14 [2,1,13,12,8,6,10,11,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step396591 : Forces 13 101 14 [2,1,0,12,8,6,10,11,7,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step334478 : Forces 13 101 13 [2,1,0,12,8,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334479 : Forces 13 101 13 [2,1,0,0,8,6,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239077 : Forces 13 101 12 [2,1,0,0,8,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334477⟩, step334478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239078 : Forces 13 101 12 [2,1,0,0,8,6,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156940 : Forces 13 101 11 [2,1,0,0,8,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239075⟩, step239076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239077⟩, True.intro⟩, step239078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239079 : Forces 13 101 12 [2,1,0,0,8,6,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239080 : Forces 13 101 12 [2,1,11,0,8,6,0,10,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334480 : Forces 13 101 13 [2,1,0,11,8,6,0,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334481 : Forces 13 101 13 [2,1,12,11,8,6,0,10,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step396592 : Forces 13 101 14 [2,1,0,11,8,6,12,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396593 : Forces 13 101 14 [2,1,13,11,8,6,12,10,7,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step396594 : Forces 13 101 14 [2,1,0,11,8,6,12,10,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step334482 : Forces 13 101 13 [2,1,0,11,8,6,12,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step396592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334483 : Forces 13 101 13 [2,1,0,11,8,6,0,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239081 : Forces 13 101 12 [2,1,0,11,8,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334482⟩, True.intro⟩, True.intro⟩, step334483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239082 : Forces 13 101 12 [2,1,0,0,8,6,11,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step334484 : Forces 13 101 13 [2,1,0,0,8,6,0,10,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334485 : Forces 13 101 13 [2,1,12,0,8,6,0,10,7,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step334486 : Forces 13 101 13 [2,1,0,12,8,6,0,10,7,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334487 : Forces 13 101 13 [2,1,0,0,8,6,12,10,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step239083 : Forces 13 101 12 [2,1,0,0,8,6,0,10,7,11,5,4] [] Required := by
  refine splitGap ?_ step334484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334485⟩, step334486⟩, True.intro⟩, True.intro⟩, step334487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156941 : Forces 13 101 11 [2,1,0,0,8,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239080⟩, step239081⟩, True.intro⟩, True.intro⟩, step239082⟩, True.intro⟩, True.intro⟩, step239083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239084 : Forces 13 101 12 [2,1,0,0,8,6,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step239085 : Forces 13 101 12 [2,1,11,0,8,6,0,0,7,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step239086 : Forces 13 101 12 [2,1,0,11,8,6,0,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step239087 : Forces 13 101 12 [2,1,0,0,8,6,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step334488 : Forces 13 101 13 [2,1,0,0,8,6,0,11,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334489 : Forces 13 101 13 [2,1,12,0,8,6,0,11,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334490 : Forces 13 101 13 [2,1,0,12,8,6,0,11,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step334491 : Forces 13 101 13 [2,1,0,0,8,6,12,11,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step239088 : Forces 13 101 12 [2,1,0,0,8,6,0,11,7,10,5,4] [] Required := by
  refine splitGap ?_ step334488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334489⟩, step334490⟩, True.intro⟩, True.intro⟩, step334491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156942 : Forces 13 101 11 [2,1,0,0,8,6,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step239084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239085⟩, step239086⟩, True.intro⟩, True.intro⟩, step239087⟩, step239088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93672 : Forces 13 101 10 [2,1,0,0,8,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156938⟩, step156939⟩, True.intro⟩, True.intro⟩, step156940⟩, step156941⟩, True.intro⟩, step156942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45469 : Forces 13 101 9 [2,1,0,0,8,6,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93672
  decide +kernel

theorem step156943 : Forces 13 101 11 [2,1,0,0,0,6,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step156944 : Forces 13 101 11 [2,1,10,0,0,6,8,0,7,0,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step239089 : Forces 13 101 12 [2,1,0,10,0,6,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239090 : Forces 13 101 12 [2,1,11,10,0,6,8,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334492 : Forces 13 101 13 [2,1,0,10,11,6,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334493 : Forces 13 101 13 [2,1,12,10,11,6,8,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step334494 : Forces 13 101 13 [2,1,0,10,11,6,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334495 : Forces 13 101 13 [2,1,0,10,11,6,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239091 : Forces 13 101 12 [2,1,0,10,11,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334494⟩, True.intro⟩, step334495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334496 : Forces 13 101 13 [2,1,0,10,0,6,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334497 : Forces 13 101 13 [2,1,12,10,0,6,8,11,7,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step334498 : Forces 13 101 13 [2,1,0,10,12,6,8,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334499 : Forces 13 101 13 [2,1,0,10,0,6,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step239092 : Forces 13 101 12 [2,1,0,10,0,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334497⟩, True.intro⟩, step334498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239093 : Forces 13 101 12 [2,1,0,10,0,6,8,0,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step156945 : Forces 13 101 11 [2,1,0,10,0,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239090⟩, True.intro⟩, step239091⟩, True.intro⟩, True.intro⟩, step239092⟩, True.intro⟩, step239093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239094 : Forces 13 101 12 [2,1,0,0,10,6,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239095 : Forces 13 101 12 [2,1,11,0,10,6,8,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334500 : Forces 13 101 13 [2,1,0,11,10,6,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334501 : Forces 13 101 13 [2,1,12,11,10,6,8,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step334502 : Forces 13 101 13 [2,1,0,11,10,6,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334503 : Forces 13 101 13 [2,1,0,11,10,6,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239096 : Forces 13 101 12 [2,1,0,11,10,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334502⟩, True.intro⟩, step334503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334504 : Forces 13 101 13 [2,1,0,0,10,6,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334505 : Forces 13 101 13 [2,1,12,0,10,6,8,11,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step396595 : Forces 13 101 14 [2,1,0,12,10,6,8,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396596 : Forces 13 101 14 [2,1,13,12,10,6,8,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step396597 : Forces 13 101 14 [2,1,0,12,10,6,8,11,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step334506 : Forces 13 101 13 [2,1,0,12,10,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334507 : Forces 13 101 13 [2,1,0,0,10,6,8,11,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step239097 : Forces 13 101 12 [2,1,0,0,10,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334505⟩, step334506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239098 : Forces 13 101 12 [2,1,0,0,10,6,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156946 : Forces 13 101 11 [2,1,0,0,10,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239095⟩, step239096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239097⟩, True.intro⟩, step239098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239099 : Forces 13 101 12 [2,1,0,0,0,6,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239100 : Forces 13 101 12 [2,1,11,0,0,6,8,10,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334508 : Forces 13 101 13 [2,1,0,11,0,6,8,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334509 : Forces 13 101 13 [2,1,12,11,0,6,8,10,7,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step334510 : Forces 13 101 13 [2,1,0,11,12,6,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334511 : Forces 13 101 13 [2,1,0,11,0,6,8,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239101 : Forces 13 101 12 [2,1,0,11,0,6,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334509⟩, True.intro⟩, step334510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239102 : Forces 13 101 12 [2,1,0,0,11,6,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step239103 : Forces 13 101 12 [2,1,0,0,0,6,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step156947 : Forces 13 101 11 [2,1,0,0,0,6,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239100⟩, step239101⟩, step239102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156948 : Forces 13 101 11 [2,1,0,0,0,6,8,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93673 : Forces 13 101 10 [2,1,0,0,0,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step156943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156944⟩, step156945⟩, step156946⟩, True.intro⟩, True.intro⟩, step156947⟩, True.intro⟩, step156948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45470 : Forces 13 101 9 [2,1,0,0,0,6,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93673
  decide +kernel

theorem step156949 : Forces 13 101 11 [2,1,0,0,0,6,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step156950 : Forces 13 101 11 [2,1,10,0,0,6,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step239104 : Forces 13 101 12 [2,1,0,10,0,6,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step396598 : Forces 13 101 14 [2,1,11,10,0,6,0,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step396599 : Forces 13 101 14 [2,1,11,10,13,6,0,8,7,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step396600 : Forces 13 101 14 [2,1,11,10,0,6,13,8,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step396601 : Forces 13 101 14 [2,1,11,10,0,6,0,8,7,13,5,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step334512 : Forces 13 101 13 [2,1,11,10,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396599⟩, True.intro⟩, step396600⟩, True.intro⟩, True.intro⟩, step396601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239105 : Forces 13 101 12 [2,1,11,10,0,6,0,8,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334512
  decide +kernel

theorem step334513 : Forces 13 101 13 [2,1,0,10,11,6,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334514 : Forces 13 101 13 [2,1,12,10,11,6,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334515 : Forces 13 101 13 [2,1,0,10,11,6,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334516 : Forces 13 101 13 [2,1,0,10,11,6,0,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239106 : Forces 13 101 12 [2,1,0,10,11,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334515⟩, True.intro⟩, True.intro⟩, step334516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334517 : Forces 13 101 13 [2,1,0,10,0,6,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334518 : Forces 13 101 13 [2,1,12,10,0,6,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396602 : Forces 13 101 14 [2,1,0,10,12,6,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396603 : Forces 13 101 14 [2,1,13,10,12,6,11,8,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step396604 : Forces 13 101 14 [2,1,0,10,12,6,11,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step334519 : Forces 13 101 13 [2,1,0,10,12,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334520 : Forces 13 101 13 [2,1,0,10,0,6,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239107 : Forces 13 101 12 [2,1,0,10,0,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334518⟩, True.intro⟩, step334519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239108 : Forces 13 101 12 [2,1,0,10,0,6,0,8,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156951 : Forces 13 101 11 [2,1,0,10,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239105⟩, True.intro⟩, step239106⟩, True.intro⟩, step239107⟩, True.intro⟩, True.intro⟩, step239108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239109 : Forces 13 101 12 [2,1,0,0,10,6,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239110 : Forces 13 101 12 [2,1,11,0,10,6,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step334521 : Forces 13 101 13 [2,1,0,11,10,6,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334522 : Forces 13 101 13 [2,1,12,11,10,6,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334523 : Forces 13 101 13 [2,1,0,11,10,6,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334524 : Forces 13 101 13 [2,1,0,11,10,6,0,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239111 : Forces 13 101 12 [2,1,0,11,10,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334523⟩, True.intro⟩, True.intro⟩, step334524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334525 : Forces 13 101 13 [2,1,0,0,10,6,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334526 : Forces 13 101 13 [2,1,12,0,10,6,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396605 : Forces 13 101 14 [2,1,0,12,10,6,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396606 : Forces 13 101 14 [2,1,13,12,10,6,11,8,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step396607 : Forces 13 101 14 [2,1,0,12,10,6,11,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step334527 : Forces 13 101 13 [2,1,0,12,10,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334528 : Forces 13 101 13 [2,1,0,0,10,6,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239112 : Forces 13 101 12 [2,1,0,0,10,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334526⟩, step334527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239113 : Forces 13 101 12 [2,1,0,0,10,6,0,8,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156952 : Forces 13 101 11 [2,1,0,0,10,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239110⟩, step239111⟩, True.intro⟩, True.intro⟩, step239112⟩, True.intro⟩, True.intro⟩, step239113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239114 : Forces 13 101 12 [2,1,0,0,0,6,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239115 : Forces 13 101 12 [2,1,11,0,0,6,10,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step334529 : Forces 13 101 13 [2,1,0,11,0,6,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334530 : Forces 13 101 13 [2,1,12,11,0,6,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334531 : Forces 13 101 13 [2,1,0,11,12,6,10,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334532 : Forces 13 101 13 [2,1,0,11,0,6,10,8,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step239116 : Forces 13 101 12 [2,1,0,11,0,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334530⟩, True.intro⟩, step334531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334533 : Forces 13 101 13 [2,1,0,0,11,6,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334534 : Forces 13 101 13 [2,1,12,0,11,6,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396608 : Forces 13 101 14 [2,1,0,12,11,6,10,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396609 : Forces 13 101 14 [2,1,13,12,11,6,10,8,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step396610 : Forces 13 101 14 [2,1,0,12,11,6,10,8,7,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step334535 : Forces 13 101 13 [2,1,0,12,11,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334536 : Forces 13 101 13 [2,1,0,0,11,6,10,8,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239117 : Forces 13 101 12 [2,1,0,0,11,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334534⟩, step334535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239118 : Forces 13 101 12 [2,1,0,0,0,6,10,8,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156953 : Forces 13 101 11 [2,1,0,0,0,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239115⟩, step239116⟩, step239117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156954 : Forces 13 101 11 [2,1,0,0,0,6,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93674 : Forces 13 101 10 [2,1,0,0,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step156949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156950⟩, step156951⟩, step156952⟩, True.intro⟩, step156953⟩, True.intro⟩, True.intro⟩, step156954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45471 : Forces 13 101 9 [2,1,0,0,0,6,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93674
  decide +kernel

theorem step45472 : Forces 13 101 9 [2,1,0,0,0,6,0,0,7,8,5,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20054 : Forces 13 101 8 [2,1,0,0,0,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step45466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45467⟩, step45468⟩, step45469⟩, True.intro⟩, step45470⟩, step45471⟩, True.intro⟩, step45472⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
