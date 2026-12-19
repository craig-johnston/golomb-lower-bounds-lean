import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32260 : Forces 13 101 9 [1,3,0,0,6,5,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step32261 : Forces 13 101 9 [1,3,8,0,6,5,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step68718 : Forces 13 101 10 [1,3,0,8,6,5,0,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step68719 : Forces 13 101 10 [1,3,9,8,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c8),(1,p 0x32c98a4934c839839ca),(1,p 0x64c5289a239cc)] ?_
  decide +kernel

theorem step68720 : Forces 13 101 10 [1,3,0,8,6,5,9,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68721 : Forces 13 101 10 [1,3,0,8,6,5,0,9,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step125510 : Forces 13 101 11 [1,3,0,8,6,5,0,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step125511 : Forces 13 101 11 [1,3,10,8,6,5,0,0,7,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step125512 : Forces 13 101 11 [1,3,0,8,6,5,10,0,7,9,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a4c9483894184a0a34618830c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step125513 : Forces 13 101 11 [1,3,0,8,6,5,0,10,7,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125514 : Forces 13 101 11 [1,3,0,8,6,5,0,0,7,9,10,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step68722 : Forces 13 101 10 [1,3,0,8,6,5,0,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step125510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125512⟩, step125513⟩, True.intro⟩, True.intro⟩, step125514⟩, True.intro⟩
  decide +kernel

theorem step68723 : Forces 13 101 10 [1,3,0,8,6,5,0,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32262 : Forces 13 101 9 [1,3,0,8,6,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68720⟩, step68721⟩, True.intro⟩, step68722⟩, step68723⟩, True.intro⟩
  decide +kernel

theorem step68724 : Forces 13 101 10 [1,3,0,0,6,5,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68725 : Forces 13 101 10 [1,3,9,0,6,5,8,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step68726 : Forces 13 101 10 [1,3,0,9,6,5,8,0,7,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step68727 : Forces 13 101 10 [1,3,0,0,6,5,8,9,7,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step125515 : Forces 13 101 11 [1,3,0,0,6,5,8,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125516 : Forces 13 101 11 [1,3,10,0,6,5,8,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125517 : Forces 13 101 11 [1,3,0,10,6,5,8,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125518 : Forces 13 101 11 [1,3,0,0,6,5,8,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125519 : Forces 13 101 11 [1,3,0,0,6,5,8,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step68728 : Forces 13 101 10 [1,3,0,0,6,5,8,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step125515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125516⟩, step125517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125518⟩, True.intro⟩, True.intro⟩, step125519⟩, True.intro⟩
  decide +kernel

theorem step68729 : Forces 13 101 10 [1,3,0,0,6,5,8,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32263 : Forces 13 101 9 [1,3,0,0,6,5,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68725⟩, step68726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68727⟩, True.intro⟩, step68728⟩, step68729⟩, True.intro⟩
  decide +kernel

theorem step68730 : Forces 13 101 10 [1,3,0,0,6,5,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step68731 : Forces 13 101 10 [1,3,9,0,6,5,0,8,7,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step68732 : Forces 13 101 10 [1,3,0,9,6,5,0,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step68733 : Forces 13 101 10 [1,3,0,0,6,5,9,8,7,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125520 : Forces 13 101 11 [1,3,0,0,6,5,0,8,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125521 : Forces 13 101 11 [1,3,10,0,6,5,0,8,7,9,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125522 : Forces 13 101 11 [1,3,0,10,6,5,0,8,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125523 : Forces 13 101 11 [1,3,0,0,6,5,10,8,7,9,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step369023 : Forces 13 101 14 [1,3,0,0,6,5,0,8,7,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369024 : Forces 13 101 14 [1,3,13,0,6,5,0,8,7,9,10,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step369025 : Forces 13 101 14 [1,3,0,13,6,5,0,8,7,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step369026 : Forces 13 101 14 [1,3,0,0,6,5,13,8,7,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289563 : Forces 13 101 13 [1,3,0,0,6,5,0,8,7,9,10,2] [] Required := by
  refine splitGap ?_ step369023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369024⟩, step369025⟩, True.intro⟩, True.intro⟩, step369026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199638 : Forces 13 101 12 [1,3,0,0,6,5,0,8,7,9,10,2] [] Required := by
  refine advance 10 12 ?_ step289563
  decide +kernel

theorem step125524 : Forces 13 101 11 [1,3,0,0,6,5,0,8,7,9,10,2] [] Required := by
  refine advance 4 6 ?_ step199638
  decide +kernel

theorem step68734 : Forces 13 101 10 [1,3,0,0,6,5,0,8,7,9,0,2] [] Required := by
  refine splitGap ?_ step125520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125521⟩, step125522⟩, True.intro⟩, True.intro⟩, step125523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125524⟩, True.intro⟩
  decide +kernel

theorem step68735 : Forces 13 101 10 [1,3,0,0,6,5,0,8,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32264 : Forces 13 101 9 [1,3,0,0,6,5,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step68730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68731⟩, step68732⟩, True.intro⟩, True.intro⟩, step68733⟩, True.intro⟩, True.intro⟩, step68734⟩, step68735⟩, True.intro⟩
  decide +kernel

theorem step68736 : Forces 13 101 10 [1,3,0,0,6,5,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68737 : Forces 13 101 10 [1,3,9,0,6,5,0,0,7,8,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316932a92730839478c41862083102),(185,p 0xc98b5113c73982908),(555,p 0xc5ac89e39cc),(1112,p 0x316b2239ce)] ?_
  decide +kernel

theorem step68738 : Forces 13 101 10 [1,3,0,9,6,5,0,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step125525 : Forces 13 101 11 [1,3,0,0,6,5,9,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125526 : Forces 13 101 11 [1,3,10,0,6,5,9,0,7,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125527 : Forces 13 101 11 [1,3,0,10,6,5,9,0,7,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step125528 : Forces 13 101 11 [1,3,0,0,6,5,9,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125529 : Forces 13 101 11 [1,3,0,0,6,5,9,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step68739 : Forces 13 101 10 [1,3,0,0,6,5,9,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step125525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125526⟩, step125527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125528⟩, True.intro⟩, True.intro⟩, step125529⟩, True.intro⟩
  decide +kernel

theorem step125530 : Forces 13 101 11 [1,3,0,0,6,5,0,9,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125531 : Forces 13 101 11 [1,3,10,0,6,5,0,9,7,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125532 : Forces 13 101 11 [1,3,0,10,6,5,0,9,7,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125533 : Forces 13 101 11 [1,3,0,0,6,5,10,9,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step369027 : Forces 13 101 14 [1,3,0,0,6,5,0,9,7,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369028 : Forces 13 101 14 [1,3,13,0,6,5,0,9,7,8,10,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369029 : Forces 13 101 14 [1,3,0,13,6,5,0,9,7,8,10,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step369030 : Forces 13 101 14 [1,3,0,0,6,5,13,9,7,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step289564 : Forces 13 101 13 [1,3,0,0,6,5,0,9,7,8,10,2] [] Required := by
  refine splitGap ?_ step369027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369028⟩, step369029⟩, True.intro⟩, True.intro⟩, step369030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199639 : Forces 13 101 12 [1,3,0,0,6,5,0,9,7,8,10,2] [] Required := by
  refine advance 10 12 ?_ step289564
  decide +kernel

theorem step125534 : Forces 13 101 11 [1,3,0,0,6,5,0,9,7,8,10,2] [] Required := by
  refine advance 4 6 ?_ step199639
  decide +kernel

theorem step68740 : Forces 13 101 10 [1,3,0,0,6,5,0,9,7,8,0,2] [] Required := by
  refine splitGap ?_ step125530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125531⟩, step125532⟩, True.intro⟩, True.intro⟩, step125533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125534⟩, True.intro⟩
  decide +kernel

theorem step68741 : Forces 13 101 10 [1,3,0,0,6,5,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32265 : Forces 13 101 9 [1,3,0,0,6,5,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step68736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68737⟩, step68738⟩, True.intro⟩, True.intro⟩, step68739⟩, step68740⟩, True.intro⟩, True.intro⟩, step68741⟩, True.intro⟩
  decide +kernel

theorem step68742 : Forces 13 101 10 [1,3,0,0,6,5,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68743 : Forces 13 101 10 [1,3,9,0,6,5,0,0,7,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x1931492a990730739478c41862083102),(4616,p 0x294a2239ce)] ?_
  decide +kernel

theorem step289565 : Forces 13 101 13 [1,3,0,9,6,5,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step289566 : Forces 13 101 13 [1,3,12,9,6,5,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step369031 : Forces 13 101 14 [1,3,0,9,6,5,12,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369032 : Forces 13 101 14 [1,3,13,9,6,5,12,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step369033 : Forces 13 101 14 [1,3,0,9,6,5,12,13,7,0,8,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step369034 : Forces 13 101 14 [1,3,0,9,6,5,12,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289567 : Forces 13 101 13 [1,3,0,9,6,5,12,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step369031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369033⟩, True.intro⟩, step369034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289568 : Forces 13 101 13 [1,3,0,9,6,5,0,12,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step289569 : Forces 13 101 13 [1,3,0,9,6,5,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step199640 : Forces 13 101 12 [1,3,0,9,6,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289567⟩, step289568⟩, True.intro⟩, step289569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125535 : Forces 13 101 11 [1,3,0,9,6,5,0,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step199640
  decide +kernel

theorem step68744 : Forces 13 101 10 [1,3,0,9,6,5,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125535
  decide +kernel

theorem step289570 : Forces 13 101 13 [1,3,0,0,6,5,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289571 : Forces 13 101 13 [1,3,12,0,6,5,9,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step369035 : Forces 13 101 14 [1,3,0,12,6,5,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369036 : Forces 13 101 14 [1,3,13,12,6,5,9,0,7,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step369037 : Forces 13 101 14 [1,3,0,12,6,5,9,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step369038 : Forces 13 101 14 [1,3,0,12,6,5,9,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step289572 : Forces 13 101 13 [1,3,0,12,6,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step369035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369037⟩, True.intro⟩, step369038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369039 : Forces 13 101 14 [1,3,0,0,6,5,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step436424 : Forces 13 101 16 [1,3,13,0,6,5,9,12,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436425 : Forces 13 101 16 [1,3,13,15,6,5,9,12,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step436426 : Forces 13 101 16 [1,3,13,0,6,5,9,12,7,15,8,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step414135 : Forces 13 101 15 [1,3,13,0,6,5,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step436424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369040 : Forces 13 101 14 [1,3,13,0,6,5,9,12,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step414135
  decide +kernel

theorem step369041 : Forces 13 101 14 [1,3,0,13,6,5,9,12,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step369042 : Forces 13 101 14 [1,3,0,0,6,5,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step289573 : Forces 13 101 13 [1,3,0,0,6,5,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step369039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369040⟩, step369041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289574 : Forces 13 101 13 [1,3,0,0,6,5,9,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step199641 : Forces 13 101 12 [1,3,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289571⟩, step289572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289573⟩, True.intro⟩, step289574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125536 : Forces 13 101 11 [1,3,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step199641
  decide +kernel

theorem step68745 : Forces 13 101 10 [1,3,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125536
  decide +kernel

theorem step289575 : Forces 13 101 13 [1,3,0,0,6,5,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step289576 : Forces 13 101 13 [1,3,12,0,6,5,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step369043 : Forces 13 101 14 [1,3,0,12,6,5,0,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step369044 : Forces 13 101 14 [1,3,13,12,6,5,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369045 : Forces 13 101 14 [1,3,0,12,6,5,13,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step369046 : Forces 13 101 14 [1,3,0,12,6,5,0,9,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step289577 : Forces 13 101 13 [1,3,0,12,6,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step369043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369045⟩, True.intro⟩, True.intro⟩, step369046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369047 : Forces 13 101 14 [1,3,0,0,6,5,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369048 : Forces 13 101 14 [1,3,13,0,6,5,12,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369049 : Forces 13 101 14 [1,3,0,13,6,5,12,9,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step369050 : Forces 13 101 14 [1,3,0,0,6,5,12,9,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289578 : Forces 13 101 13 [1,3,0,0,6,5,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step369047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369048⟩, step369049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369051 : Forces 13 101 14 [1,3,0,0,6,5,0,9,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369052 : Forces 13 101 14 [1,3,13,0,6,5,0,9,7,12,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step369053 : Forces 13 101 14 [1,3,0,13,6,5,0,9,7,12,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step369054 : Forces 13 101 14 [1,3,0,0,6,5,13,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step289579 : Forces 13 101 13 [1,3,0,0,6,5,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step369051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369052⟩, step369053⟩, True.intro⟩, True.intro⟩, step369054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199642 : Forces 13 101 12 [1,3,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step289575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289576⟩, step289577⟩, True.intro⟩, True.intro⟩, step289578⟩, True.intro⟩, True.intro⟩, step289579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125537 : Forces 13 101 11 [1,3,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step199642
  decide +kernel

theorem step68746 : Forces 13 101 10 [1,3,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125537
  decide +kernel

theorem step289580 : Forces 13 101 13 [1,3,0,0,6,5,0,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step289581 : Forces 13 101 13 [1,3,12,0,6,5,0,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step369055 : Forces 13 101 14 [1,3,0,12,6,5,0,0,7,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step369056 : Forces 13 101 14 [1,3,13,12,6,5,0,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369057 : Forces 13 101 14 [1,3,0,12,6,5,13,0,7,9,8,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step414136 : Forces 13 101 15 [1,3,0,12,6,5,0,13,7,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414137 : Forces 13 101 15 [1,3,14,12,6,5,0,13,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414138 : Forces 13 101 15 [1,3,0,12,6,5,14,13,7,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369058 : Forces 13 101 14 [1,3,0,12,6,5,0,13,7,9,8,2] [] Required := by
  refine splitGap ?_ step414136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289582 : Forces 13 101 13 [1,3,0,12,6,5,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step369055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369057⟩, step369058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289583 : Forces 13 101 13 [1,3,0,0,6,5,12,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step289584 : Forces 13 101 13 [1,3,0,0,6,5,0,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199643 : Forces 13 101 12 [1,3,0,0,6,5,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step289580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289581⟩, step289582⟩, True.intro⟩, True.intro⟩, step289583⟩, step289584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125538 : Forces 13 101 11 [1,3,0,0,6,5,0,0,7,9,8,2] [] Required := by
  refine advance 4 6 ?_ step199643
  decide +kernel

theorem step68747 : Forces 13 101 10 [1,3,0,0,6,5,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125538
  decide +kernel

theorem step32266 : Forces 13 101 9 [1,3,0,0,6,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step68742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68743⟩, step68744⟩, True.intro⟩, True.intro⟩, step68745⟩, step68746⟩, True.intro⟩, step68747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14464 : Forces 13 101 8 [1,3,0,0,6,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32261⟩, step32262⟩, True.intro⟩, True.intro⟩, step32263⟩, step32264⟩, True.intro⟩, step32265⟩, step32266⟩, True.intro⟩
  decide +kernel

theorem step32267 : Forces 13 101 9 [1,3,0,0,6,5,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step32268 : Forces 13 101 9 [1,3,8,0,6,5,0,0,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step68748 : Forces 13 101 10 [1,3,0,8,6,5,0,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step68749 : Forces 13 101 10 [1,3,9,8,6,5,0,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step68750 : Forces 13 101 10 [1,3,0,8,6,5,9,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step68751 : Forces 13 101 10 [1,3,0,8,6,5,0,9,0,7,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step125539 : Forces 13 101 11 [1,3,0,8,6,5,0,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step125540 : Forces 13 101 11 [1,3,10,8,6,5,0,0,9,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step125541 : Forces 13 101 11 [1,3,0,8,6,5,10,0,9,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step125542 : Forces 13 101 11 [1,3,0,8,6,5,0,10,9,7,0,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step125543 : Forces 13 101 11 [1,3,0,8,6,5,0,0,9,7,10,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step68752 : Forces 13 101 10 [1,3,0,8,6,5,0,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step125539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125541⟩, step125542⟩, True.intro⟩, True.intro⟩, step125543⟩, True.intro⟩
  decide +kernel

theorem step68753 : Forces 13 101 10 [1,3,0,8,6,5,0,0,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32269 : Forces 13 101 9 [1,3,0,8,6,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68750⟩, step68751⟩, step68752⟩, True.intro⟩, step68753⟩, True.intro⟩
  decide +kernel

theorem step68754 : Forces 13 101 10 [1,3,0,0,6,5,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68755 : Forces 13 101 10 [1,3,9,0,6,5,8,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step68756 : Forces 13 101 10 [1,3,0,9,6,5,8,0,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941442083c718838c2),(555,p 0x19316a2a42101c318818c2),(1667,p 0x316b264210)] ?_
  decide +kernel

theorem step68757 : Forces 13 101 10 [1,3,0,0,6,5,8,9,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125544 : Forces 13 101 11 [1,3,0,0,6,5,8,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125545 : Forces 13 101 11 [1,3,10,0,6,5,8,0,9,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125546 : Forces 13 101 11 [1,3,0,10,6,5,8,0,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125547 : Forces 13 101 11 [1,3,0,0,6,5,8,10,9,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step125548 : Forces 13 101 11 [1,3,0,0,6,5,8,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68758 : Forces 13 101 10 [1,3,0,0,6,5,8,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step125544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125545⟩, step125546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125547⟩, True.intro⟩, True.intro⟩, step125548⟩, True.intro⟩
  decide +kernel

theorem step68759 : Forces 13 101 10 [1,3,0,0,6,5,8,0,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32270 : Forces 13 101 9 [1,3,0,0,6,5,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68755⟩, step68756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68757⟩, step68758⟩, True.intro⟩, step68759⟩, True.intro⟩
  decide +kernel

theorem step68760 : Forces 13 101 10 [1,3,0,0,6,5,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125549 : Forces 13 101 11 [1,3,9,0,6,5,0,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step125550 : Forces 13 101 11 [1,3,9,10,6,5,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step125551 : Forces 13 101 11 [1,3,9,0,6,5,10,8,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x19316a326250292714930949488e41872083902),(1538,p 0x3262d45494a02908),(192,p 0xc98b50a4a42908)] ?_
  decide +kernel

theorem step125552 : Forces 13 101 11 [1,3,9,0,6,5,0,8,10,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125553 : Forces 13 101 11 [1,3,9,0,6,5,0,8,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68761 : Forces 13 101 10 [1,3,9,0,6,5,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step125549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125550⟩, True.intro⟩, True.intro⟩, step125551⟩, True.intro⟩, step125552⟩, True.intro⟩, step125553⟩, True.intro⟩
  decide +kernel

theorem step68762 : Forces 13 101 10 [1,3,0,9,6,5,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step68763 : Forces 13 101 10 [1,3,0,0,6,5,9,8,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125554 : Forces 13 101 11 [1,3,0,0,6,5,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125555 : Forces 13 101 11 [1,3,10,0,6,5,0,8,9,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125556 : Forces 13 101 11 [1,3,0,10,6,5,0,8,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125557 : Forces 13 101 11 [1,3,0,0,6,5,10,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125558 : Forces 13 101 11 [1,3,0,0,6,5,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68764 : Forces 13 101 10 [1,3,0,0,6,5,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step125554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125555⟩, step125556⟩, True.intro⟩, True.intro⟩, step125557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125558⟩, True.intro⟩
  decide +kernel

theorem step68765 : Forces 13 101 10 [1,3,0,0,6,5,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32271 : Forces 13 101 9 [1,3,0,0,6,5,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step68760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68761⟩, step68762⟩, True.intro⟩, True.intro⟩, step68763⟩, True.intro⟩, step68764⟩, True.intro⟩, step68765⟩, True.intro⟩
  decide +kernel

theorem step68766 : Forces 13 101 10 [1,3,0,0,6,5,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68767 : Forces 13 101 10 [1,3,9,0,6,5,0,0,8,7,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step68768 : Forces 13 101 10 [1,3,0,9,6,5,0,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step125559 : Forces 13 101 11 [1,3,0,0,6,5,9,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125560 : Forces 13 101 11 [1,3,10,0,6,5,9,0,8,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125561 : Forces 13 101 11 [1,3,0,10,6,5,9,0,8,7,0,2] [] Required := by
  refine priced 5002 [(345,p 0x19316a18b499290714830941442083c618830c2),(172,p 0x64c5a842101c318818c2),(1552,p 0x5ad6)] ?_
  decide +kernel

theorem step125562 : Forces 13 101 11 [1,3,0,0,6,5,9,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125563 : Forces 13 101 11 [1,3,0,0,6,5,9,0,8,7,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step68769 : Forces 13 101 10 [1,3,0,0,6,5,9,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step125559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125560⟩, step125561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125562⟩, True.intro⟩, True.intro⟩, step125563⟩, True.intro⟩
  decide +kernel

theorem step125564 : Forces 13 101 11 [1,3,0,0,6,5,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125565 : Forces 13 101 11 [1,3,10,0,6,5,0,9,8,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125566 : Forces 13 101 11 [1,3,0,10,6,5,0,9,8,7,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step125567 : Forces 13 101 11 [1,3,0,0,6,5,10,9,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125568 : Forces 13 101 11 [1,3,0,0,6,5,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68770 : Forces 13 101 10 [1,3,0,0,6,5,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step125564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125565⟩, step125566⟩, True.intro⟩, True.intro⟩, step125567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125568⟩, True.intro⟩
  decide +kernel

theorem step68771 : Forces 13 101 10 [1,3,0,0,6,5,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step32272 : Forces 13 101 9 [1,3,0,0,6,5,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step68766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68767⟩, step68768⟩, True.intro⟩, True.intro⟩, step68769⟩, step68770⟩, True.intro⟩, True.intro⟩, step68771⟩, True.intro⟩
  decide +kernel

theorem step68772 : Forces 13 101 10 [1,3,0,0,6,5,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step68773 : Forces 13 101 10 [1,3,9,0,6,5,0,0,0,7,8,2] [] Required := by
  refine priced 10001 [(435,p 0xcaa890730839478c41862083102),(217,p 0xcaa88e730739468841842082102),(3044,p 0x5513c73982108)] ?_
  decide +kernel

theorem step68774 : Forces 13 101 10 [1,3,0,9,6,5,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step68775 : Forces 13 101 10 [1,3,0,0,6,5,9,0,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step289585 : Forces 13 101 13 [1,3,0,0,6,5,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step289586 : Forces 13 101 13 [1,3,12,0,6,5,0,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step369059 : Forces 13 101 14 [1,3,0,12,6,5,0,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369060 : Forces 13 101 14 [1,3,13,12,6,5,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369061 : Forces 13 101 14 [1,3,0,12,6,5,13,9,0,7,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step414139 : Forces 13 101 15 [1,3,0,12,6,5,0,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414140 : Forces 13 101 15 [1,3,14,12,6,5,0,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414141 : Forces 13 101 15 [1,3,0,12,6,5,14,9,13,7,8,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step369062 : Forces 13 101 14 [1,3,0,12,6,5,0,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step414139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289587 : Forces 13 101 13 [1,3,0,12,6,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step369059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369061⟩, True.intro⟩, step369062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289588 : Forces 13 101 13 [1,3,0,0,6,5,12,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step369063 : Forces 13 101 14 [1,3,0,0,6,5,0,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369064 : Forces 13 101 14 [1,3,13,0,6,5,0,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369065 : Forces 13 101 14 [1,3,0,13,6,5,0,9,12,7,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step369066 : Forces 13 101 14 [1,3,0,0,6,5,13,9,12,7,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step289589 : Forces 13 101 13 [1,3,0,0,6,5,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step369063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369064⟩, step369065⟩, True.intro⟩, True.intro⟩, step369066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199644 : Forces 13 101 12 [1,3,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step289585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289586⟩, step289587⟩, True.intro⟩, True.intro⟩, step289588⟩, True.intro⟩, step289589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125569 : Forces 13 101 11 [1,3,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step199644
  decide +kernel

theorem step68776 : Forces 13 101 10 [1,3,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125569
  decide +kernel

theorem step68777 : Forces 13 101 10 [1,3,0,0,6,5,0,0,9,7,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step32273 : Forces 13 101 9 [1,3,0,0,6,5,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step68772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68773⟩, step68774⟩, True.intro⟩, True.intro⟩, step68775⟩, step68776⟩, step68777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14465 : Forces 13 101 8 [1,3,0,0,6,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32268⟩, step32269⟩, True.intro⟩, True.intro⟩, step32270⟩, step32271⟩, step32272⟩, True.intro⟩, step32273⟩, True.intro⟩
  decide +kernel

end Pure13L101
