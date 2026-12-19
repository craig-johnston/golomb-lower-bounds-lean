import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32386 : Forces 13 101 9 [1,3,0,0,7,5,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step32387 : Forces 13 101 9 [1,3,8,0,7,5,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step69094 : Forces 13 101 10 [1,3,0,8,7,5,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step69095 : Forces 13 101 10 [1,3,9,8,7,5,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step69096 : Forces 13 101 10 [1,3,0,8,7,5,9,0,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69097 : Forces 13 101 10 [1,3,0,8,7,5,0,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69098 : Forces 13 101 10 [1,3,0,8,7,5,0,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step125958 : Forces 13 101 11 [1,3,0,8,7,5,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125959 : Forces 13 101 11 [1,3,10,8,7,5,0,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step125960 : Forces 13 101 11 [1,3,0,8,7,5,10,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step125961 : Forces 13 101 11 [1,3,0,8,7,5,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step369455 : Forces 13 101 14 [1,3,0,8,7,5,0,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step369456 : Forces 13 101 14 [1,3,13,8,7,5,0,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step369457 : Forces 13 101 14 [1,3,0,8,7,5,13,0,6,10,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369458 : Forces 13 101 14 [1,3,0,8,7,5,0,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290119 : Forces 13 101 13 [1,3,0,8,7,5,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step369455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369457⟩, step369458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199910 : Forces 13 101 12 [1,3,0,8,7,5,0,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step290119
  decide +kernel

theorem step125962 : Forces 13 101 11 [1,3,0,8,7,5,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199910
  decide +kernel

theorem step69099 : Forces 13 101 10 [1,3,0,8,7,5,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step125958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125960⟩, step125961⟩, True.intro⟩, step125962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32388 : Forces 13 101 9 [1,3,0,8,7,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69096⟩, step69097⟩, True.intro⟩, step69098⟩, step69099⟩, True.intro⟩
  decide +kernel

theorem step69100 : Forces 13 101 10 [1,3,0,0,7,5,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69101 : Forces 13 101 10 [1,3,9,0,7,5,8,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step69102 : Forces 13 101 10 [1,3,0,9,7,5,8,0,6,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x325294)] ?_
  decide +kernel

theorem step69103 : Forces 13 101 10 [1,3,0,0,7,5,8,9,6,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125963 : Forces 13 101 11 [1,3,0,0,7,5,8,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125964 : Forces 13 101 11 [1,3,10,0,7,5,8,0,6,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step199911 : Forces 13 101 12 [1,3,0,10,7,5,8,0,6,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199912 : Forces 13 101 12 [1,3,11,10,7,5,8,0,6,9,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step199913 : Forces 13 101 12 [1,3,0,10,7,5,8,11,6,9,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step199914 : Forces 13 101 12 [1,3,0,10,7,5,8,0,6,9,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step125965 : Forces 13 101 11 [1,3,0,10,7,5,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step199911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199913⟩, True.intro⟩, True.intro⟩, step199914⟩, True.intro⟩
  decide +kernel

theorem step125966 : Forces 13 101 11 [1,3,0,0,7,5,8,10,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125967 : Forces 13 101 11 [1,3,0,0,7,5,8,0,6,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69104 : Forces 13 101 10 [1,3,0,0,7,5,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step125963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125964⟩, step125965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125966⟩, True.intro⟩, True.intro⟩, step125967⟩, True.intro⟩
  decide +kernel

theorem step125968 : Forces 13 101 11 [1,3,0,0,7,5,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step125969 : Forces 13 101 11 [1,3,10,0,7,5,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step414375 : Forces 13 101 15 [1,3,0,10,7,5,8,0,6,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414376 : Forces 13 101 15 [1,3,14,10,7,5,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step414377 : Forces 13 101 15 [1,3,0,10,7,5,8,14,6,0,9,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step414378 : Forces 13 101 15 [1,3,0,10,7,5,8,0,6,14,9,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step369459 : Forces 13 101 14 [1,3,0,10,7,5,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step414375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414377⟩, True.intro⟩, step414378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290120 : Forces 13 101 13 [1,3,0,10,7,5,8,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step369459
  decide +kernel

theorem step199915 : Forces 13 101 12 [1,3,0,10,7,5,8,0,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step290120
  decide +kernel

theorem step125970 : Forces 13 101 11 [1,3,0,10,7,5,8,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199915
  decide +kernel

theorem step125971 : Forces 13 101 11 [1,3,0,0,7,5,8,10,6,0,9,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step414379 : Forces 13 101 15 [1,3,0,0,7,5,8,0,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414380 : Forces 13 101 15 [1,3,14,0,7,5,8,0,6,10,9,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step414381 : Forces 13 101 15 [1,3,0,14,7,5,8,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step414382 : Forces 13 101 15 [1,3,0,0,7,5,8,14,6,10,9,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step369460 : Forces 13 101 14 [1,3,0,0,7,5,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step414379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414380⟩, step414381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290121 : Forces 13 101 13 [1,3,0,0,7,5,8,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step369460
  decide +kernel

theorem step199916 : Forces 13 101 12 [1,3,0,0,7,5,8,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step290121
  decide +kernel

theorem step125972 : Forces 13 101 11 [1,3,0,0,7,5,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199916
  decide +kernel

theorem step69105 : Forces 13 101 10 [1,3,0,0,7,5,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step125968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125969⟩, step125970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125971⟩, True.intro⟩, step125972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32389 : Forces 13 101 9 [1,3,0,0,7,5,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69101⟩, step69102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69103⟩, True.intro⟩, step69104⟩, step69105⟩, True.intro⟩
  decide +kernel

theorem step69106 : Forces 13 101 10 [1,3,0,0,7,5,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step69107 : Forces 13 101 10 [1,3,9,0,7,5,0,8,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step69108 : Forces 13 101 10 [1,3,0,9,7,5,0,8,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step69109 : Forces 13 101 10 [1,3,0,0,7,5,9,8,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step125973 : Forces 13 101 11 [1,3,0,0,7,5,0,8,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125974 : Forces 13 101 11 [1,3,10,0,7,5,0,8,6,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125975 : Forces 13 101 11 [1,3,0,10,7,5,0,8,6,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125976 : Forces 13 101 11 [1,3,0,0,7,5,10,8,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125977 : Forces 13 101 11 [1,3,0,0,7,5,0,8,6,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69110 : Forces 13 101 10 [1,3,0,0,7,5,0,8,6,9,0,2] [] Required := by
  refine splitGap ?_ step125973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125974⟩, step125975⟩, True.intro⟩, True.intro⟩, step125976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125977⟩, True.intro⟩
  decide +kernel

theorem step125978 : Forces 13 101 11 [1,3,0,0,7,5,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step125979 : Forces 13 101 11 [1,3,10,0,7,5,0,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125980 : Forces 13 101 11 [1,3,0,10,7,5,0,8,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step369461 : Forces 13 101 14 [1,3,0,0,7,5,10,8,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369462 : Forces 13 101 14 [1,3,13,0,7,5,10,8,6,0,9,2] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step369463 : Forces 13 101 14 [1,3,0,13,7,5,10,8,6,0,9,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step369464 : Forces 13 101 14 [1,3,0,0,7,5,10,8,6,13,9,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step290122 : Forces 13 101 13 [1,3,0,0,7,5,10,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step369461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369462⟩, step369463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199917 : Forces 13 101 12 [1,3,0,0,7,5,10,8,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step290122
  decide +kernel

theorem step125981 : Forces 13 101 11 [1,3,0,0,7,5,10,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199917
  decide +kernel

theorem step369465 : Forces 13 101 14 [1,3,0,0,7,5,0,8,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369466 : Forces 13 101 14 [1,3,13,0,7,5,0,8,6,10,9,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step369467 : Forces 13 101 14 [1,3,0,13,7,5,0,8,6,10,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369468 : Forces 13 101 14 [1,3,0,0,7,5,13,8,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step290123 : Forces 13 101 13 [1,3,0,0,7,5,0,8,6,10,9,2] [] Required := by
  refine splitGap ?_ step369465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369466⟩, step369467⟩, True.intro⟩, True.intro⟩, step369468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199918 : Forces 13 101 12 [1,3,0,0,7,5,0,8,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step290123
  decide +kernel

theorem step125982 : Forces 13 101 11 [1,3,0,0,7,5,0,8,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199918
  decide +kernel

theorem step69111 : Forces 13 101 10 [1,3,0,0,7,5,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step125978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125979⟩, step125980⟩, True.intro⟩, True.intro⟩, step125981⟩, True.intro⟩, True.intro⟩, step125982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32390 : Forces 13 101 9 [1,3,0,0,7,5,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step69106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69107⟩, step69108⟩, True.intro⟩, True.intro⟩, step69109⟩, True.intro⟩, True.intro⟩, step69110⟩, step69111⟩, True.intro⟩
  decide +kernel

theorem step69112 : Forces 13 101 10 [1,3,0,0,7,5,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step69113 : Forces 13 101 10 [1,3,9,0,7,5,0,0,6,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step125983 : Forces 13 101 11 [1,3,0,9,7,5,0,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step125984 : Forces 13 101 11 [1,3,10,9,7,5,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step199919 : Forces 13 101 12 [1,3,0,9,7,5,10,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199920 : Forces 13 101 12 [1,3,11,9,7,5,10,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step199921 : Forces 13 101 12 [1,3,0,9,7,5,10,11,6,8,0,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step199922 : Forces 13 101 12 [1,3,0,9,7,5,10,0,6,8,11,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step125985 : Forces 13 101 11 [1,3,0,9,7,5,10,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step199919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199921⟩, True.intro⟩, True.intro⟩, step199922⟩, True.intro⟩
  decide +kernel

theorem step125986 : Forces 13 101 11 [1,3,0,9,7,5,0,10,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125987 : Forces 13 101 11 [1,3,0,9,7,5,0,0,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69114 : Forces 13 101 10 [1,3,0,9,7,5,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step125983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125985⟩, step125986⟩, True.intro⟩, True.intro⟩, step125987⟩, True.intro⟩
  decide +kernel

theorem step69115 : Forces 13 101 10 [1,3,0,0,7,5,9,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step125988 : Forces 13 101 11 [1,3,0,0,7,5,0,9,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125989 : Forces 13 101 11 [1,3,10,0,7,5,0,9,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step125990 : Forces 13 101 11 [1,3,0,10,7,5,0,9,6,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125991 : Forces 13 101 11 [1,3,0,0,7,5,10,9,6,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step125992 : Forces 13 101 11 [1,3,0,0,7,5,0,9,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69116 : Forces 13 101 10 [1,3,0,0,7,5,0,9,6,8,0,2] [] Required := by
  refine splitGap ?_ step125988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125989⟩, step125990⟩, True.intro⟩, True.intro⟩, step125991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125992⟩, True.intro⟩
  decide +kernel

theorem step125993 : Forces 13 101 11 [1,3,0,0,7,5,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step125994 : Forces 13 101 11 [1,3,10,0,7,5,0,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step125995 : Forces 13 101 11 [1,3,0,10,7,5,0,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step125996 : Forces 13 101 11 [1,3,0,0,7,5,10,0,6,8,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step125997 : Forces 13 101 11 [1,3,0,0,7,5,0,10,6,8,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step69117 : Forces 13 101 10 [1,3,0,0,7,5,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step125993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125994⟩, step125995⟩, True.intro⟩, True.intro⟩, step125996⟩, step125997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32391 : Forces 13 101 9 [1,3,0,0,7,5,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69113⟩, step69114⟩, True.intro⟩, True.intro⟩, step69115⟩, step69116⟩, True.intro⟩, True.intro⟩, step69117⟩, True.intro⟩
  decide +kernel

theorem step69118 : Forces 13 101 10 [1,3,0,0,7,5,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step69119 : Forces 13 101 10 [1,3,9,0,7,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step199923 : Forces 13 101 12 [1,3,0,9,7,5,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199924 : Forces 13 101 12 [1,3,11,9,7,5,0,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step199925 : Forces 13 101 12 [1,3,0,9,7,5,11,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step369469 : Forces 13 101 14 [1,3,0,9,7,5,0,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369470 : Forces 13 101 14 [1,3,13,9,7,5,0,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step369471 : Forces 13 101 14 [1,3,0,9,7,5,13,11,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step369472 : Forces 13 101 14 [1,3,0,9,7,5,0,11,6,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step290124 : Forces 13 101 13 [1,3,0,9,7,5,0,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step369469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369471⟩, True.intro⟩, True.intro⟩, step369472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199926 : Forces 13 101 12 [1,3,0,9,7,5,0,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step290124
  decide +kernel

theorem step199927 : Forces 13 101 12 [1,3,0,9,7,5,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step125998 : Forces 13 101 11 [1,3,0,9,7,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199925⟩, step199926⟩, True.intro⟩, step199927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69120 : Forces 13 101 10 [1,3,0,9,7,5,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125998
  decide +kernel

theorem step199928 : Forces 13 101 12 [1,3,0,0,7,5,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199929 : Forces 13 101 12 [1,3,11,0,7,5,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step369473 : Forces 13 101 14 [1,3,0,11,7,5,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369474 : Forces 13 101 14 [1,3,13,11,7,5,9,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step436509 : Forces 13 101 16 [1,3,0,11,7,5,9,13,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436510 : Forces 13 101 16 [1,3,15,11,7,5,9,13,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step436511 : Forces 13 101 16 [1,3,0,11,7,5,9,13,6,15,8,2] [] Required := by
  refine collision 3 6 9 11 23 ?_
  decide +kernel

theorem step414383 : Forces 13 101 15 [1,3,0,11,7,5,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step436509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369475 : Forces 13 101 14 [1,3,0,11,7,5,9,13,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step414383
  decide +kernel

theorem step369476 : Forces 13 101 14 [1,3,0,11,7,5,9,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step290125 : Forces 13 101 13 [1,3,0,11,7,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step369473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369475⟩, True.intro⟩, step369476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199930 : Forces 13 101 12 [1,3,0,11,7,5,9,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step290125
  decide +kernel

theorem step369477 : Forces 13 101 14 [1,3,0,0,7,5,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369478 : Forces 13 101 14 [1,3,13,0,7,5,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step369479 : Forces 13 101 14 [1,3,0,13,7,5,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369480 : Forces 13 101 14 [1,3,0,0,7,5,9,11,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step290126 : Forces 13 101 13 [1,3,0,0,7,5,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step369477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369478⟩, step369479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199931 : Forces 13 101 12 [1,3,0,0,7,5,9,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step290126
  decide +kernel

theorem step199932 : Forces 13 101 12 [1,3,0,0,7,5,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step125999 : Forces 13 101 11 [1,3,0,0,7,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199929⟩, step199930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199931⟩, True.intro⟩, step199932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69121 : Forces 13 101 10 [1,3,0,0,7,5,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125999
  decide +kernel

theorem step199933 : Forces 13 101 12 [1,3,0,0,7,5,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199934 : Forces 13 101 12 [1,3,11,0,7,5,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step369481 : Forces 13 101 14 [1,3,0,11,7,5,0,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369482 : Forces 13 101 14 [1,3,13,11,7,5,0,9,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step369483 : Forces 13 101 14 [1,3,0,11,7,5,13,9,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step369484 : Forces 13 101 14 [1,3,0,11,7,5,0,9,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step290127 : Forces 13 101 13 [1,3,0,11,7,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step369481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369483⟩, True.intro⟩, True.intro⟩, step369484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199935 : Forces 13 101 12 [1,3,0,11,7,5,0,9,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step290127
  decide +kernel

theorem step369485 : Forces 13 101 14 [1,3,0,0,7,5,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369486 : Forces 13 101 14 [1,3,13,0,7,5,11,9,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step369487 : Forces 13 101 14 [1,3,0,13,7,5,11,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369488 : Forces 13 101 14 [1,3,0,0,7,5,11,9,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step290128 : Forces 13 101 13 [1,3,0,0,7,5,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step369485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369486⟩, step369487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199936 : Forces 13 101 12 [1,3,0,0,7,5,11,9,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step290128
  decide +kernel

theorem step369489 : Forces 13 101 14 [1,3,0,0,7,5,0,9,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369490 : Forces 13 101 14 [1,3,13,0,7,5,0,9,6,11,8,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step369491 : Forces 13 101 14 [1,3,0,13,7,5,0,9,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369492 : Forces 13 101 14 [1,3,0,0,7,5,13,9,6,11,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step290129 : Forces 13 101 13 [1,3,0,0,7,5,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step369489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369490⟩, step369491⟩, True.intro⟩, True.intro⟩, step369492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199937 : Forces 13 101 12 [1,3,0,0,7,5,0,9,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step290129
  decide +kernel

theorem step126000 : Forces 13 101 11 [1,3,0,0,7,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step199933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199934⟩, step199935⟩, True.intro⟩, True.intro⟩, step199936⟩, True.intro⟩, True.intro⟩, step199937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69122 : Forces 13 101 10 [1,3,0,0,7,5,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126000
  decide +kernel

theorem step199938 : Forces 13 101 12 [1,3,0,0,7,5,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step199939 : Forces 13 101 12 [1,3,11,0,7,5,0,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step199940 : Forces 13 101 12 [1,3,0,11,7,5,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step199941 : Forces 13 101 12 [1,3,0,0,7,5,11,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step199942 : Forces 13 101 12 [1,3,0,0,7,5,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126001 : Forces 13 101 11 [1,3,0,0,7,5,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step199938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199939⟩, step199940⟩, True.intro⟩, True.intro⟩, step199941⟩, step199942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69123 : Forces 13 101 10 [1,3,0,0,7,5,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126001
  decide +kernel

theorem step32392 : Forces 13 101 9 [1,3,0,0,7,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step69118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69119⟩, step69120⟩, True.intro⟩, True.intro⟩, step69121⟩, step69122⟩, True.intro⟩, step69123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14486 : Forces 13 101 8 [1,3,0,0,7,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32387⟩, step32388⟩, True.intro⟩, True.intro⟩, step32389⟩, step32390⟩, True.intro⟩, step32391⟩, step32392⟩, True.intro⟩
  decide +kernel

end Pure13L101
