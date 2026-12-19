import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22106 : Forces 14 118 10 [3,1,0,0,5,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step22107 : Forces 14 118 10 [3,1,9,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344831468a41852082902),(2,p 0x2d6b2689e318c)] ?_
  decide +kernel

theorem step22108 : Forces 14 118 10 [3,1,0,9,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step41274 : Forces 14 118 11 [3,1,0,0,5,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step41275 : Forces 14 118 11 [3,1,10,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step41276 : Forces 14 118 11 [3,1,0,10,5,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step79434 : Forces 14 118 12 [3,1,0,0,5,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step79435 : Forces 14 118 12 [3,1,11,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46d7290712830841478c41862082902),(1,p 0x366ad4655250710830841468a41852082102),(2,p 0x2d6b264210)] ?_
  decide +kernel

theorem step79436 : Forces 14 118 12 [3,1,0,11,5,9,10,0,0,7,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step127677 : Forces 14 118 13 [3,1,0,0,5,9,10,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127678 : Forces 14 118 13 [3,1,12,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0xd9ab51b2d2814938949878c41862083102),(454,p 0x6cd5a8b94940949c68a41852082902),(2273,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step127679 : Forces 14 118 13 [3,1,0,12,5,9,10,11,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127680 : Forces 14 118 13 [3,1,0,0,5,9,10,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step127681 : Forces 14 118 13 [3,1,0,0,5,9,10,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step79437 : Forces 14 118 12 [3,1,0,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127678⟩, step127679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127680⟩, True.intro⟩, step127681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79438 : Forces 14 118 12 [3,1,0,0,5,9,10,0,11,7,0,6,2] [] Required := by
  refine priced 10001 [(382,p 0x366ad435692e520e290612828f34618828c2),(446,p 0x366ad435692e520e250610828f34518828c2),(255,p 0x6cd5a8990838b1c318818c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step79439 : Forces 14 118 12 [3,1,0,0,5,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41277 : Forces 14 118 11 [3,1,0,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79435⟩, step79436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79437⟩, step79438⟩, True.intro⟩, step79439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79440 : Forces 14 118 12 [3,1,0,0,5,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79441 : Forces 14 118 12 [3,1,11,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 9996 [(377,p 0x366ad46cd4a0a94730939478c41862083102),(566,p 0x366ad454a4a0990730839468a41852082902),(1510,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step79442 : Forces 14 118 12 [3,1,0,11,5,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step127682 : Forces 14 118 13 [3,1,0,0,5,9,11,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127683 : Forces 14 118 13 [3,1,12,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0xd9ab51b2d2814938949878c41862083102),(454,p 0x6cd5a8b94940949c68a41852082902),(2273,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step127684 : Forces 14 118 13 [3,1,0,12,5,9,11,10,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127685 : Forces 14 118 13 [3,1,0,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step127686 : Forces 14 118 13 [3,1,0,0,5,9,11,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step79443 : Forces 14 118 12 [3,1,0,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127683⟩, step127684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127685⟩, True.intro⟩, step127686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79444 : Forces 14 118 12 [3,1,0,0,5,9,0,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79445 : Forces 14 118 12 [3,1,0,0,5,9,0,10,0,7,11,6,2] [] Required := by
  refine priced 10001 [(385,p 0xd9a941524e612729134618830c2),(384,p 0xb94941320e610728d2c518820c2),(385,p 0xa9294111ce60e728b1c318818c2),(384,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step41278 : Forces 14 118 11 [3,1,0,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79441⟩, step79442⟩, True.intro⟩, True.intro⟩, step79443⟩, True.intro⟩, step79444⟩, True.intro⟩, step79445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41279 : Forces 14 118 11 [3,1,0,0,5,9,0,0,10,7,0,6,2] [] Required := by
  refine priced 10001 [(661,p 0x6cd5a86ad265528e612728f34618830c2),(83,p 0x6cd5a86ad25d524e610728f34518828c2),(82,p 0x6cd5a85ad24d11ce60e728b1c318818c2),(331,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step41280 : Forces 14 118 11 [3,1,0,0,5,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1b5d524e610728f34518828c2),(417,p 0x154511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step22109 : Forces 14 118 10 [3,1,0,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41275⟩, step41276⟩, True.intro⟩, True.intro⟩, step41277⟩, step41278⟩, step41279⟩, True.intro⟩, step41280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41281 : Forces 14 118 11 [3,1,0,0,5,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41282 : Forces 14 118 11 [3,1,10,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 99 [(1,p 0x6cd5a8dae520e4c831478c41862082902),(4,p 0x6cd5a8daa520e4c831468a41852082902),(5,p 0x6cd5a8baa4a0e44831468a41852082902),(3,p 0x6cd5a8aa6420e3c73142908),(9,p 0x4c8420318c)] ?_
  decide +kernel

theorem step41283 : Forces 14 118 11 [3,1,0,10,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step79446 : Forces 14 118 12 [3,1,0,0,5,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step79447 : Forces 14 118 12 [3,1,11,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step79448 : Forces 14 118 12 [3,1,0,11,5,10,9,0,0,7,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step127687 : Forces 14 118 13 [3,1,0,0,5,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172383 : Forces 14 118 15 [3,1,12,0,5,10,9,11,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172384 : Forces 14 118 15 [3,1,12,14,5,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172385 : Forces 14 118 15 [3,1,12,0,5,10,9,11,14,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48b5a078c41862082902),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step172386 : Forces 14 118 15 [3,1,12,0,5,10,9,11,0,7,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158182 : Forces 14 118 14 [3,1,12,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step172383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172385⟩, True.intro⟩, step172386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127688 : Forces 14 118 13 [3,1,12,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158182
  decide +kernel

theorem step127689 : Forces 14 118 13 [3,1,0,12,5,10,9,11,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127690 : Forces 14 118 13 [3,1,0,0,5,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step127691 : Forces 14 118 13 [3,1,0,0,5,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step79449 : Forces 14 118 12 [3,1,0,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127688⟩, step127689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127690⟩, True.intro⟩, step127691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79450 : Forces 14 118 12 [3,1,0,0,5,10,9,0,11,7,0,6,2] [] Required := by
  refine priced 10001 [(382,p 0x366ad435692e520e290612828f34618828c2),(446,p 0x366ad435692e520e250610828f34518828c2),(255,p 0x6cd5a8990838b1c318818c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step79451 : Forces 14 118 12 [3,1,0,0,5,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41284 : Forces 14 118 11 [3,1,0,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79447⟩, step79448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79449⟩, step79450⟩, True.intro⟩, step79451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79452 : Forces 14 118 12 [3,1,0,0,5,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step79453 : Forces 14 118 12 [3,1,11,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(185,p 0x366ad46cb4a0524e4c831468a41852082902),(371,p 0x366ad45ca4a0524e4c831468a41852082902),(555,p 0x366ad45ca4a04a4e44831468a41852082902),(1667,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step79454 : Forces 14 118 12 [3,1,0,11,5,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step127692 : Forces 14 118 13 [3,1,0,0,5,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127693 : Forces 14 118 13 [3,1,12,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step127694 : Forces 14 118 13 [3,1,0,12,5,11,9,10,0,7,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127695 : Forces 14 118 13 [3,1,0,0,5,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step127696 : Forces 14 118 13 [3,1,0,0,5,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step79455 : Forces 14 118 12 [3,1,0,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127693⟩, step127694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127695⟩, True.intro⟩, step127696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79456 : Forces 14 118 12 [3,1,0,0,5,0,9,10,11,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79457 : Forces 14 118 12 [3,1,0,0,5,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41285 : Forces 14 118 11 [3,1,0,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79453⟩, step79454⟩, True.intro⟩, step79455⟩, True.intro⟩, True.intro⟩, step79456⟩, True.intro⟩, step79457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41286 : Forces 14 118 11 [3,1,0,0,5,0,9,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step41287 : Forces 14 118 11 [3,1,0,0,5,0,9,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(588,p 0x1b5ca41c890628f2c518828c2),(196,p 0x1754941c890628d2c518828c2),(981,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22110 : Forces 14 118 10 [3,1,0,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41282⟩, step41283⟩, True.intro⟩, step41284⟩, True.intro⟩, step41285⟩, step41286⟩, True.intro⟩, step41287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41288 : Forces 14 118 11 [3,1,0,0,5,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step41289 : Forces 14 118 11 [3,1,10,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d9694154c831468a41852082902),(667,p 0x6cd5a8b94941344831468a41852082902),(445,p 0x16b5894a489a318a),(444,p 0x16b5894a479a318a)] ?_
  decide +kernel

theorem step41290 : Forces 14 118 11 [3,1,0,10,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step79458 : Forces 14 118 12 [3,1,0,0,5,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79459 : Forces 14 118 12 [3,1,11,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step79460 : Forces 14 118 12 [3,1,0,11,5,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x366ad46cc4a0a94730839441c834618830c2),(1,p 0x1b356a2a525044839839ca2c418820c2),(2,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step127697 : Forces 14 118 13 [3,1,0,0,5,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172387 : Forces 14 118 15 [3,1,12,0,5,10,11,9,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172388 : Forces 14 118 15 [3,1,12,14,5,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step172389 : Forces 14 118 15 [3,1,12,0,5,10,11,9,14,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step172390 : Forces 14 118 15 [3,1,12,0,5,10,11,9,0,7,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step158183 : Forces 14 118 14 [3,1,12,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step172387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172389⟩, True.intro⟩, step172390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127698 : Forces 14 118 13 [3,1,12,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step158183
  decide +kernel

theorem step127699 : Forces 14 118 13 [3,1,0,12,5,10,11,9,0,7,0,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step127700 : Forces 14 118 13 [3,1,0,0,5,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step127701 : Forces 14 118 13 [3,1,0,0,5,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step79461 : Forces 14 118 12 [3,1,0,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127698⟩, step127699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127700⟩, True.intro⟩, step127701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79462 : Forces 14 118 12 [3,1,0,0,5,10,0,9,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79463 : Forces 14 118 12 [3,1,0,0,5,10,0,9,0,7,11,6,2] [] Required := by
  refine priced 10001 [(385,p 0xd9a941524e612729134618830c2),(384,p 0xb94941320e610728d2c518820c2),(385,p 0xa9294111ce60e728b1c318818c2),(384,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step41291 : Forces 14 118 11 [3,1,0,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79459⟩, step79460⟩, True.intro⟩, True.intro⟩, step79461⟩, True.intro⟩, step79462⟩, True.intro⟩, step79463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79464 : Forces 14 118 12 [3,1,0,0,5,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step79465 : Forces 14 118 12 [3,1,11,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(185,p 0x366ad46cb4a0524e4c831468a41852082902),(371,p 0x366ad45ca4a0524e4c831468a41852082902),(555,p 0x366ad45ca4a04a4e44831468a41852082902),(1667,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step79466 : Forces 14 118 12 [3,1,0,11,5,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad46cb4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step127702 : Forces 14 118 13 [3,1,0,0,5,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127703 : Forces 14 118 13 [3,1,12,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step127704 : Forces 14 118 13 [3,1,0,12,5,11,10,9,0,7,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x1b356a2e52502c418820c2)] ?_
  decide +kernel

theorem step127705 : Forces 14 118 13 [3,1,0,0,5,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step127706 : Forces 14 118 13 [3,1,0,0,5,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step79467 : Forces 14 118 12 [3,1,0,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127703⟩, step127704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127705⟩, True.intro⟩, step127706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79468 : Forces 14 118 12 [3,1,0,0,5,0,10,9,11,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79469 : Forces 14 118 12 [3,1,0,0,5,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step41292 : Forces 14 118 11 [3,1,0,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79465⟩, step79466⟩, True.intro⟩, step79467⟩, True.intro⟩, True.intro⟩, step79468⟩, True.intro⟩, step79469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41293 : Forces 14 118 11 [3,1,0,0,5,0,0,9,10,7,0,6,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step41294 : Forces 14 118 11 [3,1,0,0,5,0,0,9,0,7,10,6,2] [] Required := by
  refine priced 10000 [(227,p 0x1b35282a992629134618828c2),(228,p 0x1b2d282a990628f2c518828c2),(378,p 0x17292826890628d2c518828c2),(152,p 0x1525282288e628b1c318818c2),(530,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22111 : Forces 14 118 10 [3,1,0,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41289⟩, step41290⟩, True.intro⟩, step41291⟩, step41292⟩, True.intro⟩, step41293⟩, True.intro⟩, step41294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22112 : Forces 14 118 10 [3,1,0,0,5,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f34518828c2),(217,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step22113 : Forces 14 118 10 [3,1,0,0,5,0,0,0,0,7,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11957 : Forces 14 118 9 [3,1,0,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step22106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22107⟩, step22108⟩, True.intro⟩, step22109⟩, step22110⟩, step22111⟩, step22112⟩, True.intro⟩, step22113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5072 : Forces 14 118 8 [3,1,0,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step11957
  decide +kernel

theorem step5073 : Forces 14 118 8 [3,1,0,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0xdb6ba6990628f2c518828c2),(834,p 0xba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2154 : Forces 14 118 7 [3,1,0,0,0,5,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa49cc44f34518828c2),(2,p 0xdb6daaaa641cc3cd24418820c2),(2,p 0xdb6aa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2155 : Forces 14 118 7 [3,1,6,0,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(278,p 0x6db6db5d528e62268c41862083102),(278,p 0x6db6db5d524e62268c41862083102),(555,p 0x6db5d54d120e61a48841842082102),(278,p 0x1b6d75534473986922106),(555,p 0x6d755344f1ce61a2108),(556,p 0x6d755344739c294a)] ?_
  decide +kernel

theorem step2156 : Forces 14 118 7 [3,1,0,6,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(303,p 0x6db6db5d524e622414834618830c2),(152,p 0x6db6db5d324e622394834618830c2),(606,p 0x6db6d755324e61e314824418820c2),(151,p 0x6db6d555320e61e314824418820c2),(152,p 0x6cb5ac9a239ce)] ?_
  decide +kernel

theorem step2157 : Forces 14 118 7 [3,1,0,0,6,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(225,p 0x6db6db6d528e612729134618830c2),(135,p 0x6db6db5d528e612728f34618830c2),(271,p 0x6db6db5d324e610728f34618830c2),(90,p 0x6db6554d120e60e728d1c318818c2),(45,p 0x6db5d54d120e60e728d1c318818c2),(585,p 0x6db5d54d11ce60e728b1c318818c2),(271,p 0x36b94a50842018c6)] ?_
  decide +kernel

theorem step5074 : Forces 14 118 8 [3,1,0,0,0,5,6,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c4a0c44f34518828c2),(2,p 0x6db6d554941c420c3cd24418820c2),(2,p 0x36daa9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5075 : Forces 14 118 8 [3,1,7,0,0,5,6,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step5076 : Forces 14 118 8 [3,1,0,7,0,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(61,p 0x36db6db66a0e2d062a494844818840c2),(305,p 0x36db6dae520e250622394834518828c2),(366,p 0x36db6baa4a0e21061e394824418820c2),(244,p 0x36db6aaa4a0e21061e314824418820c2),(365,p 0x36db2aa64a0e21061e314824418820c2),(122,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step5077 : Forces 14 118 8 [3,1,0,0,7,5,6,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(171,p 0x36db6dae520e29061282913c718838c2),(572,p 0x36db6dae520e250610828f34518828c2),(57,p 0x36db6baa520e250610828d1c318818c2),(57,p 0x1b6db553210710830d1c318818c2),(400,p 0xdb6aa699083891c318818c2),(57,p 0xdb6aa689083891c318818c2),(457,p 0xdae5294)] ?_
  decide +kernel

theorem step5078 : Forces 14 118 8 [3,1,0,0,0,5,6,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x36db6d9a940a49c524c4d13c618830c2),(97,p 0x36db6d9a940a49c524c4d134618830c2),(97,p 0x36db6d9a940a49c524c4cf34618830c2),(65,p 0x36db6d96940a49c524c4cf34618830c2),(97,p 0x36db6d94940949c4a4c44f34618830c2),(420,p 0x36db6b94940949c4a4c3cd24418820c2),(195,p 0x1b6db54a4a04a4e3cd24418820c2),(64,p 0xdb6daa4a503cd24418818c2),(292,p 0x36daa4a523491c318818c2),(873,p 0x6318)] ?_
  decide +kernel

theorem step5079 : Forces 14 118 8 [3,1,0,0,0,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(19,p 0x36db66a926cd41c5a0c5513c718838c2),(174,p 0x36db66a925ca41c520c4cf3c718830c2),(252,p 0x36db66a925ca41c4a0c44f34518828c2),(251,p 0x36db65a9254941c4a0c3cd24418820c2),(426,p 0x36db65a924c941c4a0c3cd24418820c2),(232,p 0x1b6d5294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step5080 : Forces 14 118 8 [3,1,0,0,0,5,6,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(36,p 0x36d9ab51b5ca41c520c4cf3c718830c2),(466,p 0x36d9ab51b5ca41c4a0c44f34518828c2),(502,p 0x36d9ab51754941c420c44d24418820c2),(179,p 0x36d9ab51554941c420c3cd24418820c2),(71,p 0x1b64b5a8aa2420e3c91c318818c2),(180,p 0x1b2d6b2a42102c91c318818c2)] ?_
  decide +kernel

theorem step5081 : Forces 14 118 8 [3,1,0,0,0,5,6,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(127,p 0x366b166db5ca41c4a0c4cf34518828c2),(126,p 0x366b166db5c941c4a0c44f34518828c2),(127,p 0x366b166db54941c4a0c44f2c418820c2),(126,p 0x366b166d94c941c4a0c44f2c418820c2),(760,p 0x366b166d74c941c4a0c3cd24418820c2),(253,p 0x1b358b2e9a6420e3cb1c318818c2),(127,p 0x1b358b2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step11958 : Forces 14 118 9 [3,1,0,0,0,5,6,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step11959 : Forces 14 118 9 [3,1,8,0,0,5,6,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step11960 : Forces 14 118 9 [3,1,0,8,0,5,6,0,0,0,0,7,2] [] Required := by
  refine priced 10002 [(417,p 0xdb6dae520e250622394834518828c2),(139,p 0xdb6baa4a0e250622394824418820c2),(277,p 0xdb6aaa4a0e21061e394824418820c2),(278,p 0xdb6aaa4a0e21061e314824418820c2),(278,p 0xdb2aa64a0e21061e314824418820c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step11961 : Forces 14 118 9 [3,1,0,0,8,5,6,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0xdb6dae520e29061282913c718838c2),(250,p 0xdb6dae520e250610828f34518828c2),(750,p 0x6d9553210710830b1c318818c2),(84,p 0x36baa89083891c318818c2)] ?_
  decide +kernel

theorem step11962 : Forces 14 118 9 [3,1,0,0,0,5,6,8,0,0,0,7,2] [] Required := by
  refine priced 9998 [(235,p 0xdb6d9a940d49c624c55344818838c2),(824,p 0x6db54a4a04a4e3cd24418820c2),(353,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step11963 : Forces 14 118 9 [3,1,0,0,0,5,6,0,8,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0xdb66a925ca41c520c4cf34618830c2),(278,p 0xdb66a9254a41c4a0c44f2c518828c2),(555,p 0xdb65a924c941c4a0c3cd24418820c2),(278,p 0x6d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step11964 : Forces 14 118 9 [3,1,0,0,0,5,6,0,0,8,0,7,2] [] Required := by
  refine priced 10003 [(427,p 0xd9ab51b54a41c520c44f34618828c2),(183,p 0xd9ab51754941c4a0c44f24418820c2),(183,p 0xd9ab51754941c4a0c3cd24418820c2),(366,p 0xd9ab51754941c420c3cd24418820c2),(243,p 0xd96b51544841c420c3c91c318818c2),(61,p 0x2d6b2642103491c318818c2)] ?_
  decide +kernel

theorem step11965 : Forces 14 118 9 [3,1,0,0,0,5,6,0,0,0,8,7,2] [] Required := by
  refine priced 9999 [(741,p 0x6d754941c4a0c44f24418820c2),(740,p 0x6d74c941c420c3cd24418820c2),(371,p 0xaa642103491c318818c2),(741,p 0x4a52)] ?_
  decide +kernel

theorem step5082 : Forces 14 118 8 [3,1,0,0,0,5,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step11958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11959⟩, step11960⟩, step11961⟩, True.intro⟩, True.intro⟩, step11962⟩, step11963⟩, step11964⟩, step11965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2158 : Forces 14 118 7 [3,1,0,0,0,5,6,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step5074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5075⟩, step5076⟩, step5077⟩, True.intro⟩, True.intro⟩, step5078⟩, step5079⟩, step5080⟩, step5081⟩, step5082⟩, True.intro⟩
  decide +kernel

end Pure14L118
