import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28173 : Forces 14 118 11 [1,3,0,0,7,5,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step28174 : Forces 14 118 11 [1,3,10,0,7,5,0,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step28175 : Forces 14 118 11 [1,3,0,10,7,5,0,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28176 : Forces 14 118 11 [1,3,0,0,7,5,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step51915 : Forces 14 118 12 [1,3,0,0,7,5,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51916 : Forces 14 118 12 [1,3,11,0,7,5,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step51917 : Forces 14 118 12 [1,3,0,11,7,5,0,10,0,0,9,6,2] [] Required := by
  refine priced 10003 [(93,p 0x1b6cd4a0a94730939441c834618830c2),(555,p 0x1b6cc4a0a92730939441c834618830c2),(93,p 0x1b5ca4a0990730839439c824418820c2),(278,p 0xdaa4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step51918 : Forces 14 118 12 [1,3,0,0,7,5,11,10,0,0,9,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step134954 : Forces 14 118 14 [1,3,0,0,7,5,0,10,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134955 : Forces 14 118 14 [1,3,13,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134956 : Forces 14 118 14 [1,3,0,13,7,5,0,10,11,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0xd9aa48d520a94730939441c834618830c2),(416,p 0xd9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step134957 : Forces 14 118 14 [1,3,0,0,7,5,13,10,11,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step161789 : Forces 14 118 15 [1,3,0,0,7,5,0,10,11,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161790 : Forces 14 118 15 [1,3,14,0,7,5,0,10,11,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161791 : Forces 14 118 15 [1,3,0,14,7,5,0,10,11,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step161792 : Forces 14 118 15 [1,3,0,0,7,5,14,10,11,13,9,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step134958 : Forces 14 118 14 [1,3,0,0,7,5,0,10,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step161789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161790⟩, step161791⟩, True.intro⟩, True.intro⟩, step161792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90926 : Forces 14 118 13 [1,3,0,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step134954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134955⟩, step134956⟩, True.intro⟩, True.intro⟩, step134957⟩, True.intro⟩, True.intro⟩, step134958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51919 : Forces 14 118 12 [1,3,0,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step90926
  decide +kernel

theorem step134959 : Forces 14 118 14 [1,3,0,0,7,5,0,10,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134960 : Forces 14 118 14 [1,3,13,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134961 : Forces 14 118 14 [1,3,0,13,7,5,0,10,0,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134962 : Forces 14 118 14 [1,3,0,0,7,5,13,10,0,11,9,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step161793 : Forces 14 118 15 [1,3,0,0,7,5,0,10,13,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161794 : Forces 14 118 15 [1,3,14,0,7,5,0,10,13,11,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161795 : Forces 14 118 15 [1,3,0,14,7,5,0,10,13,11,9,6,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step161796 : Forces 14 118 15 [1,3,0,0,7,5,14,10,13,11,9,6,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step134963 : Forces 14 118 14 [1,3,0,0,7,5,0,10,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step161793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161794⟩, step161795⟩, True.intro⟩, True.intro⟩, step161796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90927 : Forces 14 118 13 [1,3,0,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step134959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134960⟩, step134961⟩, True.intro⟩, True.intro⟩, step134962⟩, True.intro⟩, step134963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51920 : Forces 14 118 12 [1,3,0,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step90927
  decide +kernel

theorem step28177 : Forces 14 118 11 [1,3,0,0,7,5,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step51915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51916⟩, step51917⟩, True.intro⟩, True.intro⟩, step51918⟩, True.intro⟩, step51919⟩, step51920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51921 : Forces 14 118 12 [1,3,0,0,7,5,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step51922 : Forces 14 118 12 [1,3,11,0,7,5,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step51923 : Forces 14 118 12 [1,3,0,11,7,5,0,0,10,0,9,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1b35492ea92730939441c834618830c2),(454,p 0x1b35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step51924 : Forces 14 118 12 [1,3,0,0,7,5,11,0,10,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x5ca524990838d1c318818c2)] ?_
  decide +kernel

theorem step134964 : Forces 14 118 14 [1,3,0,0,7,5,0,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134965 : Forces 14 118 14 [1,3,13,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134966 : Forces 14 118 14 [1,3,0,13,7,5,0,11,10,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0xd9aa48d520a94730939441c834618830c2),(416,p 0xd9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step161797 : Forces 14 118 15 [1,3,0,0,7,5,13,11,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161798 : Forces 14 118 15 [1,3,14,0,7,5,13,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161799 : Forces 14 118 15 [1,3,0,14,7,5,13,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step161800 : Forces 14 118 15 [1,3,0,0,7,5,13,11,10,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step134967 : Forces 14 118 14 [1,3,0,0,7,5,13,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step161797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161798⟩, step161799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161801 : Forces 14 118 15 [1,3,0,0,7,5,0,11,10,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161802 : Forces 14 118 15 [1,3,14,0,7,5,0,11,10,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161803 : Forces 14 118 15 [1,3,0,14,7,5,0,11,10,13,9,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step161804 : Forces 14 118 15 [1,3,0,0,7,5,14,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step134968 : Forces 14 118 14 [1,3,0,0,7,5,0,11,10,13,9,6,2] [] Required := by
  refine splitGap ?_ step161801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161802⟩, step161803⟩, True.intro⟩, True.intro⟩, step161804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90928 : Forces 14 118 13 [1,3,0,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step134964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134965⟩, step134966⟩, True.intro⟩, True.intro⟩, step134967⟩, True.intro⟩, True.intro⟩, step134968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51925 : Forces 14 118 12 [1,3,0,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step90928
  decide +kernel

theorem step51926 : Forces 14 118 12 [1,3,0,0,7,5,0,0,10,11,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step28178 : Forces 14 118 11 [1,3,0,0,7,5,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step51921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51922⟩, step51923⟩, True.intro⟩, True.intro⟩, step51924⟩, step51925⟩, True.intro⟩, step51926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28179 : Forces 14 118 11 [1,3,0,0,7,5,0,0,0,10,9,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14927 : Forces 14 118 10 [1,3,0,0,7,5,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28174⟩, step28175⟩, True.intro⟩, True.intro⟩, step28176⟩, step28177⟩, step28178⟩, step28179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14928 : Forces 14 118 10 [1,3,0,0,0,5,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step14929 : Forces 14 118 10 [1,3,9,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step28180 : Forces 14 118 11 [1,3,0,9,0,5,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28181 : Forces 14 118 11 [1,3,10,9,0,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0xdb6aaa4a0e21061e3148),(834,p 0xdaeaa64a0e21061e3148),(833,p 0x5d54c8420294a),(833,p 0x175494a4294a),(834,p 0x2a4a52)] ?_
  decide +kernel

theorem step28182 : Forces 14 118 11 [1,3,0,9,10,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(476,p 0x6db6d5290712830941442083c718838c2),(476,p 0x1b6d54c941c420c24418820c2),(2381,p 0x2eaa64210),(477,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28183 : Forces 14 118 11 [1,3,0,9,0,5,7,10,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step51927 : Forces 14 118 12 [1,3,0,9,0,5,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51928 : Forces 14 118 12 [1,3,11,9,0,5,7,0,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step51929 : Forces 14 118 12 [1,3,0,9,11,5,7,0,10,0,0,6,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9aa497290714830941442083c618830c2),(271,p 0x36d9aa4972907148309414420834618830c2),(270,p 0x36d9aa4952907128309414420834618830c2),(811,p 0x2e5294)] ?_
  decide +kernel

theorem step51930 : Forces 14 118 12 [1,3,0,9,0,5,7,11,10,0,0,6,2] [] Required := by
  refine priced 10000 [(87,p 0x36d9aa48b520528e29462641483c618830c2),(609,p 0xdb65a92294822394824418820c2),(695,p 0xdb6529229481e314824418820c2),(174,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step134969 : Forces 14 118 14 [1,3,0,9,0,5,7,0,10,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161805 : Forces 14 118 15 [1,3,13,9,0,5,7,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161806 : Forces 14 118 15 [1,3,13,9,14,5,7,0,10,11,0,6,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step161807 : Forces 14 118 15 [1,3,13,9,0,5,7,14,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161808 : Forces 14 118 15 [1,3,13,9,0,5,7,0,10,11,14,6,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step134970 : Forces 14 118 14 [1,3,13,9,0,5,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161806⟩, True.intro⟩, True.intro⟩, step161807⟩, True.intro⟩, True.intro⟩, step161808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161809 : Forces 14 118 15 [1,3,0,9,13,5,7,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161810 : Forces 14 118 15 [1,3,14,9,13,5,7,0,10,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step161811 : Forces 14 118 15 [1,3,0,9,13,5,7,14,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161812 : Forces 14 118 15 [1,3,0,9,13,5,7,0,10,11,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step134971 : Forces 14 118 14 [1,3,0,9,13,5,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161811⟩, True.intro⟩, True.intro⟩, step161812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161813 : Forces 14 118 15 [1,3,0,9,0,5,7,13,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step161814 : Forces 14 118 15 [1,3,14,9,0,5,7,13,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step161815 : Forces 14 118 15 [1,3,0,9,14,5,7,13,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step161816 : Forces 14 118 15 [1,3,0,9,0,5,7,13,10,11,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step134972 : Forces 14 118 14 [1,3,0,9,0,5,7,13,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161814⟩, True.intro⟩, step161815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134973 : Forces 14 118 14 [1,3,0,9,0,5,7,0,10,11,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step90929 : Forces 14 118 13 [1,3,0,9,0,5,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step134969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134970⟩, True.intro⟩, step134971⟩, True.intro⟩, True.intro⟩, step134972⟩, True.intro⟩, True.intro⟩, step134973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51931 : Forces 14 118 12 [1,3,0,9,0,5,7,0,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90929
  decide +kernel

theorem step51932 : Forces 14 118 12 [1,3,0,9,0,5,7,0,10,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step28184 : Forces 14 118 11 [1,3,0,9,0,5,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51928⟩, True.intro⟩, step51929⟩, True.intro⟩, True.intro⟩, step51930⟩, True.intro⟩, step51931⟩, step51932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51933 : Forces 14 118 12 [1,3,0,9,0,5,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51934 : Forces 14 118 12 [1,3,11,9,0,5,7,0,0,10,0,6,2] [] Required := by
  refine priced 10002 [(268,p 0x366ad46d529071483111ca40e51862883142),(89,p 0x6cd5a8baa4a0e21061e3148),(1072,p 0x6cd5a8aaa4a0e21061e3148),(89,p 0x6cd5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step51935 : Forces 14 118 12 [1,3,0,9,11,5,7,0,0,10,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d72907148309414420834618830c2),(238,p 0x1b356a2ea928389418420a24418820c2),(476,p 0xd9ab5174c841c420c24418820c2),(239,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step51936 : Forces 14 118 12 [1,3,0,9,0,5,7,11,0,10,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a04a4e252622394824418820c2),(834,p 0x366ad454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step134974 : Forces 14 118 14 [1,3,0,9,0,5,7,0,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161817 : Forces 14 118 15 [1,3,13,9,0,5,7,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161818 : Forces 14 118 15 [1,3,13,9,14,5,7,0,11,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step161819 : Forces 14 118 15 [1,3,13,9,0,5,7,14,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161820 : Forces 14 118 15 [1,3,13,9,0,5,7,0,11,10,14,6,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step134975 : Forces 14 118 14 [1,3,13,9,0,5,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161818⟩, True.intro⟩, True.intro⟩, step161819⟩, True.intro⟩, True.intro⟩, step161820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161821 : Forces 14 118 15 [1,3,0,9,13,5,7,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161822 : Forces 14 118 15 [1,3,14,9,13,5,7,0,11,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step161823 : Forces 14 118 15 [1,3,0,9,13,5,7,14,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161824 : Forces 14 118 15 [1,3,0,9,13,5,7,0,11,10,14,6,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step134976 : Forces 14 118 14 [1,3,0,9,13,5,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161823⟩, True.intro⟩, True.intro⟩, step161824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161825 : Forces 14 118 15 [1,3,0,9,0,5,7,13,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step174146 : Forces 14 118 16 [1,3,14,9,0,5,7,13,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step174147 : Forces 14 118 16 [1,3,14,9,15,5,7,13,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step174148 : Forces 14 118 16 [1,3,14,9,0,5,7,13,11,10,15,6,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step161826 : Forces 14 118 15 [1,3,14,9,0,5,7,13,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step174146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161827 : Forces 14 118 15 [1,3,0,9,14,5,7,13,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step161828 : Forces 14 118 15 [1,3,0,9,0,5,7,13,11,10,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step134977 : Forces 14 118 14 [1,3,0,9,0,5,7,13,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161826⟩, True.intro⟩, step161827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134978 : Forces 14 118 14 [1,3,0,9,0,5,7,0,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step90930 : Forces 14 118 13 [1,3,0,9,0,5,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step134974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134975⟩, True.intro⟩, step134976⟩, True.intro⟩, True.intro⟩, step134977⟩, True.intro⟩, True.intro⟩, step134978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51937 : Forces 14 118 12 [1,3,0,9,0,5,7,0,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90930
  decide +kernel

theorem step51938 : Forces 14 118 12 [1,3,0,9,0,5,7,0,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step28185 : Forces 14 118 11 [1,3,0,9,0,5,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51934⟩, True.intro⟩, step51935⟩, True.intro⟩, True.intro⟩, step51936⟩, step51937⟩, True.intro⟩, step51938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28186 : Forces 14 118 11 [1,3,0,9,0,5,7,0,0,0,10,6,2] [] Required := by
  refine priced 10002 [(417,p 0x36baa4a0e250622394824418820c2),(416,p 0x36ba64a0e25061e394824418820c2),(417,p 0x36ba64a0e21061e394824418820c2),(417,p 0x36aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14930 : Forces 14 118 10 [1,3,0,9,0,5,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28181⟩, True.intro⟩, step28182⟩, True.intro⟩, True.intro⟩, step28183⟩, step28184⟩, step28185⟩, step28186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28187 : Forces 14 118 11 [1,3,0,0,9,5,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step28188 : Forces 14 118 11 [1,3,10,0,9,5,7,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step28189 : Forces 14 118 11 [1,3,0,10,9,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(476,p 0x6db6d5290712830941442083c718838c2),(476,p 0x1b6d54c941c420c24418820c2),(2381,p 0x2eaa64210),(477,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28190 : Forces 14 118 11 [1,3,0,0,9,5,7,10,0,0,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step51939 : Forces 14 118 12 [1,3,0,0,9,5,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51940 : Forces 14 118 12 [1,3,11,0,9,5,7,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51941 : Forces 14 118 12 [1,3,0,11,9,5,7,0,10,0,0,6,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9aa497290714830941442083c618830c2),(271,p 0x36d9aa4972907148309414420834618830c2),(270,p 0x36d9aa4952907128309414420834618830c2),(811,p 0x2e5294)] ?_
  decide +kernel

theorem step51942 : Forces 14 118 12 [1,3,0,0,9,5,7,11,10,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step51943 : Forces 14 118 12 [1,3,0,0,9,5,7,0,10,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step134979 : Forces 14 118 14 [1,3,0,0,9,5,7,0,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step134980 : Forces 14 118 14 [1,3,13,0,9,5,7,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174149 : Forces 14 118 16 [1,3,0,13,9,5,7,0,10,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step174150 : Forces 14 118 16 [1,3,15,13,9,5,7,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174151 : Forces 14 118 16 [1,3,0,13,9,5,7,15,10,0,11,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step174152 : Forces 14 118 16 [1,3,0,13,9,5,7,0,10,15,11,6,2] [] Required := by
  refine collision 3 7 9 13 34 ?_
  decide +kernel

theorem step161829 : Forces 14 118 15 [1,3,0,13,9,5,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step174149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174151⟩, True.intro⟩, step174152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134981 : Forces 14 118 14 [1,3,0,13,9,5,7,0,10,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step161829
  decide +kernel

theorem step134982 : Forces 14 118 14 [1,3,0,0,9,5,7,13,10,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step134983 : Forces 14 118 14 [1,3,0,0,9,5,7,0,10,13,11,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step90931 : Forces 14 118 13 [1,3,0,0,9,5,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step134979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134980⟩, step134981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134982⟩, True.intro⟩, step134983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51944 : Forces 14 118 12 [1,3,0,0,9,5,7,0,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step90931
  decide +kernel

theorem step28191 : Forces 14 118 11 [1,3,0,0,9,5,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51940⟩, step51941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51942⟩, True.intro⟩, step51943⟩, step51944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51945 : Forces 14 118 12 [1,3,0,0,9,5,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51946 : Forces 14 118 12 [1,3,11,0,9,5,7,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51947 : Forces 14 118 12 [1,3,0,11,9,5,7,0,0,10,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d72907148309414420834618830c2),(238,p 0x1b356a2ea928389418420a24418820c2),(476,p 0xd9ab5174c841c420c24418820c2),(239,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step51948 : Forces 14 118 12 [1,3,0,0,9,5,7,11,0,10,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad46cb4a0524e252612929134618830c2),(1111,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step51949 : Forces 14 118 12 [1,3,0,0,9,5,7,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step51950 : Forces 14 118 12 [1,3,0,0,9,5,7,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step28192 : Forces 14 118 11 [1,3,0,0,9,5,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51946⟩, step51947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51948⟩, step51949⟩, True.intro⟩, step51950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28193 : Forces 14 118 11 [1,3,0,0,9,5,7,0,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step14931 : Forces 14 118 10 [1,3,0,0,9,5,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28188⟩, step28189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28190⟩, step28191⟩, step28192⟩, step28193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14932 : Forces 14 118 10 [1,3,0,0,0,5,7,9,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
