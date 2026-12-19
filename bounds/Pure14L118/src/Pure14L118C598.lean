import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9123 : Forces 14 118 9 [1,4,0,0,0,3,0,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step9124 : Forces 14 118 9 [1,4,8,0,0,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step34379 : Forces 14 118 11 [1,4,0,8,0,3,0,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step34380 : Forces 14 118 11 [1,4,10,8,0,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step34381 : Forces 14 118 11 [1,4,0,8,10,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34382 : Forces 14 118 11 [1,4,0,8,0,3,10,0,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step65613 : Forces 14 118 12 [1,4,0,8,0,3,0,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65614 : Forces 14 118 12 [1,4,11,8,0,3,0,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65615 : Forces 14 118 12 [1,4,0,8,11,3,0,10,0,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step65616 : Forces 14 118 12 [1,4,0,8,0,3,11,10,0,0,6,7,2] [] Required := by
  refine priced 25 [(1,p 0x1b5c94a04a4e25262239482c418820c2),(3,p 0x1b5c94a04a4e25261e314824418820c2),(1,p 0x5494a4314a)] ?_
  decide +kernel

theorem step112424 : Forces 14 118 13 [1,4,0,8,0,3,0,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112425 : Forces 14 118 13 [1,4,12,8,0,3,0,10,11,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b294914a41320e61e3148),(1,p 0xb94a4911ce61a3148)] ?_
  decide +kernel

theorem step112426 : Forces 14 118 13 [1,4,0,8,12,3,0,10,11,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112427 : Forces 14 118 13 [1,4,0,8,0,3,12,10,11,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112428 : Forces 14 118 13 [1,4,0,8,0,3,0,10,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65617 : Forces 14 118 12 [1,4,0,8,0,3,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step112424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112425⟩, True.intro⟩, step112426⟩, True.intro⟩, step112427⟩, True.intro⟩, True.intro⟩, step112428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65618 : Forces 14 118 12 [1,4,0,8,0,3,0,10,0,11,6,7,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(476,p 0xb94941320e622314824418820c2),(715,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34383 : Forces 14 118 11 [1,4,0,8,0,3,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step65613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65614⟩, True.intro⟩, step65615⟩, True.intro⟩, step65616⟩, True.intro⟩, step65617⟩, step65618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65619 : Forces 14 118 12 [1,4,0,8,0,3,0,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65620 : Forces 14 118 12 [1,4,11,8,0,3,0,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65621 : Forces 14 118 12 [1,4,0,8,11,3,0,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(256,p 0x1b354932992730939441c834618830c2),(257,p 0x1b35492e992730939441c834618830c2),(256,p 0x1b35492e992730839441c834618828c2),(257,p 0xd96a49344839839ca24318818c2),(512,p 0x294a2239ce)] ?_
  decide +kernel

theorem step65622 : Forces 14 118 12 [1,4,0,8,0,3,11,0,10,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step112429 : Forces 14 118 13 [1,4,0,8,0,3,0,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112430 : Forces 14 118 13 [1,4,12,8,0,3,0,11,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b294914a41320e61e3148),(1,p 0xb94a4911ce61a3148)] ?_
  decide +kernel

theorem step112431 : Forces 14 118 13 [1,4,0,8,12,3,0,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112432 : Forces 14 118 13 [1,4,0,8,0,3,12,11,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112433 : Forces 14 118 13 [1,4,0,8,0,3,0,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65623 : Forces 14 118 12 [1,4,0,8,0,3,0,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step112429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112430⟩, True.intro⟩, step112431⟩, True.intro⟩, step112432⟩, True.intro⟩, True.intro⟩, step112433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65624 : Forces 14 118 12 [1,4,0,8,0,3,0,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34384 : Forces 14 118 11 [1,4,0,8,0,3,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step65619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65620⟩, True.intro⟩, step65621⟩, True.intro⟩, step65622⟩, step65623⟩, True.intro⟩, step65624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34385 : Forces 14 118 11 [1,4,0,8,0,3,0,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b55120e61e394824418820c2),(834,p 0x174d120e61a314824418820c2),(833,p 0x4d13c7398314a)] ?_
  decide +kernel

theorem step18304 : Forces 14 118 10 [1,4,0,8,0,3,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34380⟩, True.intro⟩, step34381⟩, True.intro⟩, step34382⟩, step34383⟩, step34384⟩, step34385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9125 : Forces 14 118 9 [1,4,0,8,0,3,0,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18304
  decide +kernel

theorem step9126 : Forces 14 118 9 [1,4,0,0,8,3,0,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(276,p 0x6db6d524e612729134618830c2),(55,p 0x6db6d524e612728f34618830c2),(277,p 0x6db5d324e612728f34618830c2),(331,p 0x6d54d120e60e728d1c318818c2),(442,p 0x2e9a678e73091c318818c2),(387,p 0x55344f1ce61218c6),(55,p 0x264210)] ?_
  decide +kernel

theorem step9127 : Forces 14 118 9 [1,4,0,0,0,3,8,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(79,p 0x6db54941c4a0c44f24418820c2),(873,p 0x6d74c941c4a0c44f24418820c2),(80,p 0x6d74c941c4a0c3cd24418820c2),(397,p 0x6d74c841c420c3cd24418820c2),(238,p 0x5d54c841c420c3491c318818c2),(238,p 0xba642103491c318818c2),(1032,p 0x4a52)] ?_
  decide +kernel

theorem step34386 : Forces 14 118 11 [1,4,0,0,0,3,0,8,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34387 : Forces 14 118 11 [1,4,10,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step65625 : Forces 14 118 12 [1,4,0,10,0,3,0,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65626 : Forces 14 118 12 [1,4,11,10,0,3,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65627 : Forces 14 118 12 [1,4,0,10,11,3,0,8,0,0,6,7,2] [] Required := by
  refine priced 10004 [(286,p 0x1b6cd4a0a94730939441c834618830c2),(500,p 0x1b6cb4a0992730839441c834618830c2),(143,p 0xdaa4a5044839839ca24318818c2),(285,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step65628 : Forces 14 118 12 [1,4,0,10,0,3,11,8,0,0,6,7,2] [] Required := by
  refine priced 25 [(1,p 0x1b5c94a04a4e25262239482c418820c2),(3,p 0x1b5c94a04a4e25261e314824418820c2),(1,p 0x5494a4314a)] ?_
  decide +kernel

theorem step112434 : Forces 14 118 13 [1,4,0,10,0,3,0,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112435 : Forces 14 118 13 [1,4,12,10,0,3,0,8,11,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step112436 : Forces 14 118 13 [1,4,0,10,12,3,0,8,11,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112437 : Forces 14 118 13 [1,4,0,10,0,3,12,8,11,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112438 : Forces 14 118 13 [1,4,0,10,0,3,0,8,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65629 : Forces 14 118 12 [1,4,0,10,0,3,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step112434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112435⟩, True.intro⟩, step112436⟩, True.intro⟩, step112437⟩, True.intro⟩, True.intro⟩, step112438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65630 : Forces 14 118 12 [1,4,0,10,0,3,0,8,0,11,6,7,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(476,p 0xb94941320e622314824418820c2),(715,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34388 : Forces 14 118 11 [1,4,0,10,0,3,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step65625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65626⟩, True.intro⟩, step65627⟩, True.intro⟩, step65628⟩, True.intro⟩, step65629⟩, step65630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34389 : Forces 14 118 11 [1,4,0,0,10,3,0,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34390 : Forces 14 118 11 [1,4,0,0,0,3,10,8,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step65631 : Forces 14 118 12 [1,4,0,0,0,3,0,8,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65632 : Forces 14 118 12 [1,4,11,0,0,3,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step112439 : Forces 14 118 13 [1,4,0,11,0,3,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112440 : Forces 14 118 13 [1,4,12,11,0,3,0,8,10,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x5a943c7398314a)] ?_
  decide +kernel

theorem step112441 : Forces 14 118 13 [1,4,0,11,12,3,0,8,10,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112442 : Forces 14 118 13 [1,4,0,11,0,3,12,8,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112443 : Forces 14 118 13 [1,4,0,11,0,3,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step65633 : Forces 14 118 12 [1,4,0,11,0,3,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step112439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112440⟩, True.intro⟩, step112441⟩, True.intro⟩, step112442⟩, True.intro⟩, True.intro⟩, step112443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112444 : Forces 14 118 13 [1,4,0,0,11,3,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step112445 : Forces 14 118 13 [1,4,12,0,11,3,0,8,10,0,6,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step112446 : Forces 14 118 13 [1,4,0,12,11,3,0,8,10,0,6,7,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520992730939441c834618830c2),(1,p 0x52943c739818c6)] ?_
  decide +kernel

theorem step112447 : Forces 14 118 13 [1,4,0,0,11,3,12,8,10,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112448 : Forces 14 118 13 [1,4,0,0,11,3,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step65634 : Forces 14 118 12 [1,4,0,0,11,3,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step112444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112445⟩, step112446⟩, True.intro⟩, True.intro⟩, step112447⟩, True.intro⟩, True.intro⟩, step112448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65635 : Forces 14 118 12 [1,4,0,0,0,3,11,8,10,0,6,7,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35491aa40b51c5a8c4d33c618830c2),(556,p 0x6cb52452903cd24418820c2),(778,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step65636 : Forces 14 118 12 [1,4,0,0,0,3,0,8,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34391 : Forces 14 118 11 [1,4,0,0,0,3,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step65631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65632⟩, step65633⟩, step65634⟩, True.intro⟩, step65635⟩, True.intro⟩, True.intro⟩, step65636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34392 : Forces 14 118 11 [1,4,0,0,0,3,0,8,0,10,6,7,2] [] Required := by
  refine priced 9999 [(96,p 0x1b35283259cc55134618830c2),(192,p 0x1729282641cc44d24418820c2),(1058,p 0x1729282241cc3cd24418820c2),(192,p 0x1729282241cc3cd24318818c2),(193,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step18305 : Forces 14 118 10 [1,4,0,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34387⟩, step34388⟩, step34389⟩, True.intro⟩, step34390⟩, True.intro⟩, step34391⟩, step34392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9128 : Forces 14 118 9 [1,4,0,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18305
  decide +kernel

theorem step34393 : Forces 14 118 11 [1,4,0,0,0,3,0,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34394 : Forces 14 118 11 [1,4,10,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step65637 : Forces 14 118 12 [1,4,0,10,0,3,0,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65638 : Forces 14 118 12 [1,4,11,10,0,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step65639 : Forces 14 118 12 [1,4,0,10,11,3,0,0,8,0,6,7,2] [] Required := by
  refine priced 9999 [(278,p 0x1b354936a94730939441c834618830c2),(139,p 0x1b35492e992730939441c834618830c2),(416,p 0x1b35492e992730839439c834618830c2),(556,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step65640 : Forces 14 118 12 [1,4,0,10,0,3,11,0,8,0,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b2d49264a0e25061e314824418820c2),(834,p 0x1b2d49264a0e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step112449 : Forces 14 118 13 [1,4,0,10,0,3,0,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112450 : Forces 14 118 13 [1,4,12,10,0,3,0,11,8,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x5a943c7398314a)] ?_
  decide +kernel

theorem step112451 : Forces 14 118 13 [1,4,0,10,12,3,0,11,8,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112452 : Forces 14 118 13 [1,4,0,10,0,3,12,11,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112453 : Forces 14 118 13 [1,4,0,10,0,3,0,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65641 : Forces 14 118 12 [1,4,0,10,0,3,0,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step112449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112450⟩, True.intro⟩, step112451⟩, True.intro⟩, step112452⟩, True.intro⟩, True.intro⟩, step112453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65642 : Forces 14 118 12 [1,4,0,10,0,3,0,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34395 : Forces 14 118 11 [1,4,0,10,0,3,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step65637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65638⟩, True.intro⟩, step65639⟩, True.intro⟩, step65640⟩, step65641⟩, True.intro⟩, step65642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34396 : Forces 14 118 11 [1,4,0,0,10,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34397 : Forces 14 118 11 [1,4,0,0,0,3,10,0,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step65643 : Forces 14 118 12 [1,4,0,0,0,3,0,10,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65644 : Forces 14 118 12 [1,4,11,0,0,3,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step112454 : Forces 14 118 13 [1,4,0,11,0,3,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112455 : Forces 14 118 13 [1,4,12,11,0,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x5a943c7398314a)] ?_
  decide +kernel

theorem step112456 : Forces 14 118 13 [1,4,0,11,12,3,0,10,8,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step112457 : Forces 14 118 13 [1,4,0,11,0,3,12,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112458 : Forces 14 118 13 [1,4,0,11,0,3,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step65645 : Forces 14 118 12 [1,4,0,11,0,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step112454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112455⟩, True.intro⟩, step112456⟩, True.intro⟩, step112457⟩, True.intro⟩, True.intro⟩, step112458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112459 : Forces 14 118 13 [1,4,0,0,11,3,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step112460 : Forces 14 118 13 [1,4,12,0,11,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x5a944473982908),(1111,p 0x16a50739c2908),(2222,p 0x16a50739c2108),(1112,p 0x14a50739c2108),(2222,p 0x739c2108)] ?_
  decide +kernel

theorem step112461 : Forces 14 118 13 [1,4,0,12,11,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520992730939441c834618830c2),(1,p 0x52943c739818c6)] ?_
  decide +kernel

theorem step112462 : Forces 14 118 13 [1,4,0,0,11,3,12,10,8,0,6,7,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step112463 : Forces 14 118 13 [1,4,0,0,11,3,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step65646 : Forces 14 118 12 [1,4,0,0,11,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step112459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112460⟩, step112461⟩, True.intro⟩, True.intro⟩, step112462⟩, True.intro⟩, True.intro⟩, step112463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65647 : Forces 14 118 12 [1,4,0,0,0,3,11,10,8,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd5245a9044f24418820c2),(1795,p 0x52943491c318818c2),(513,p 0x294a1a2108)] ?_
  decide +kernel

theorem step65648 : Forces 14 118 12 [1,4,0,0,0,3,0,10,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34398 : Forces 14 118 11 [1,4,0,0,0,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step65643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65644⟩, step65645⟩, step65646⟩, True.intro⟩, step65647⟩, True.intro⟩, True.intro⟩, step65648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34399 : Forces 14 118 11 [1,4,0,0,0,3,0,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step18306 : Forces 14 118 10 [1,4,0,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step34393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34394⟩, step34395⟩, step34396⟩, True.intro⟩, step34397⟩, step34398⟩, True.intro⟩, step34399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9129 : Forces 14 118 9 [1,4,0,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step18306
  decide +kernel

theorem step9130 : Forces 14 118 9 [1,4,0,0,0,3,0,0,0,8,6,7,2] [] Required := by
  refine priced 10000 [(148,p 0x36aa641cc3cd24418820c2),(963,p 0x36aa241cc3cd24418820c2),(148,p 0x2aaa241cc3cd24418820c2),(74,p 0x2a8a241cc3cd24418820c2),(593,p 0x2a8a241cc3cd1c318818c2),(74,p 0x2a89e39cc3cd1c318818c2)] ?_
  decide +kernel

theorem step3804 : Forces 14 118 8 [1,4,0,0,0,3,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step9123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9124⟩, step9125⟩, step9126⟩, True.intro⟩, step9127⟩, step9128⟩, step9129⟩, step9130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3805 : Forces 14 118 8 [1,4,0,0,0,3,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step18307 : Forces 14 118 10 [1,4,7,0,0,3,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step18308 : Forces 14 118 10 [1,4,7,9,0,3,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(227,p 0x36caa9a641cc3462902946),(1364,p 0x36caa9a239cc3462902946),(227,p 0x36aaa9a239cc3462902946),(455,p 0x6d54d3447398314a),(2727,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step18309 : Forces 14 118 10 [1,4,7,0,9,3,0,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step18310 : Forces 14 118 10 [1,4,7,0,0,3,9,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step34400 : Forces 14 118 11 [1,4,7,0,0,3,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34401 : Forces 14 118 11 [1,4,7,10,0,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34402 : Forces 14 118 11 [1,4,7,0,10,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 10004 [(164,p 0x6db6cb4a0a94730939488c41862083102),(492,p 0x6db6cb4a0992730839478c41862083102),(164,p 0x6db54a4a0890730839468a41842082102),(164,p 0x36aa64a504473982108),(1967,p 0x175494a439ce)] ?_
  decide +kernel

theorem step34403 : Forces 14 118 11 [1,4,7,0,0,3,10,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x36daa525025271e68841842082102),(476,p 0x1b55325281a2108),(952,p 0x1525291a2108)] ?_
  decide +kernel

theorem step34404 : Forces 14 118 11 [1,4,7,0,0,3,0,9,10,0,0,6,2] [] Required := by
  refine priced 10005 [(233,p 0x6db354916a41524e62278c41862083102),(697,p 0x36a94a4911ce61a48841842082102),(1396,p 0xdaa52923c73986922106),(1395,p 0xb94a50f1ce61a2108),(1860,p 0x5294)] ?_
  decide +kernel

theorem step150103 : Forces 14 118 14 [1,4,7,0,0,3,0,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step150104 : Forces 14 118 14 [1,4,7,13,0,3,0,9,0,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cb5a8a92941120e61e3148),(1,p 0x6cb5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step150105 : Forces 14 118 14 [1,4,7,0,13,3,0,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x366ad454a4a0890730739468841842082102),(1428,p 0xb5ac4a523c73982108)] ?_
  decide +kernel

theorem step150106 : Forces 14 118 14 [1,4,7,0,0,3,13,9,0,10,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xd96b51525281e48841842082102),(1,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step167961 : Forces 14 118 15 [1,4,7,0,0,3,0,9,13,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step167962 : Forces 14 118 15 [1,4,7,14,0,3,0,9,13,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step167963 : Forces 14 118 15 [1,4,7,0,14,3,0,9,13,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step167964 : Forces 14 118 15 [1,4,7,0,0,3,14,9,13,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step167965 : Forces 14 118 15 [1,4,7,0,0,3,0,9,13,10,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step150107 : Forces 14 118 14 [1,4,7,0,0,3,0,9,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step167961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167962⟩, step167963⟩, True.intro⟩, step167964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150108 : Forces 14 118 14 [1,4,7,0,0,3,0,9,0,10,13,6,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61e58841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step112464 : Forces 14 118 13 [1,4,7,0,0,3,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step150103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150104⟩, step150105⟩, True.intro⟩, step150106⟩, True.intro⟩, step150107⟩, True.intro⟩, step150108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65649 : Forces 14 118 12 [1,4,7,0,0,3,0,9,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step112464
  decide +kernel

theorem step34405 : Forces 14 118 11 [1,4,7,0,0,3,0,9,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step65649
  decide +kernel

theorem step34406 : Forces 14 118 11 [1,4,7,0,0,3,0,9,0,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18311 : Forces 14 118 10 [1,4,7,0,0,3,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34401⟩, step34402⟩, True.intro⟩, step34403⟩, True.intro⟩, step34404⟩, step34405⟩, step34406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18312 : Forces 14 118 10 [1,4,7,0,0,3,0,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(448,p 0xdb66a925d528e62278c41862083102),(149,p 0xdae52924d120e61a48841842082102),(1343,p 0x36a94a4933c73986922106),(299,p 0x2e52944cf1ce61a2108),(597,p 0x2e529444f1ce6162108),(597,p 0xa5284210)] ?_
  decide +kernel

theorem step34407 : Forces 14 118 11 [1,4,7,0,0,3,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34408 : Forces 14 118 11 [1,4,7,10,0,3,0,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(230,p 0x6cd5a8daea9473111ca40c51862883142),(115,p 0x6cd5a8baa990730f18a40c51862883142),(1034,p 0xd9ab51555320e61e3148),(115,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step34409 : Forces 14 118 11 [1,4,7,0,10,3,0,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a8daea92730839478c41862083102),(1539,p 0xb5ac9a239ce),(769,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step34410 : Forces 14 118 11 [1,4,7,0,0,3,10,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step34411 : Forces 14 118 11 [1,4,7,0,0,3,0,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94941120e61e68841842082102),(1428,p 0x2d6b12948f1ce61a2108),(2857,p 0x4a52)] ?_
  decide +kernel

theorem step34412 : Forces 14 118 11 [1,4,7,0,0,3,0,0,10,9,0,6,2] [] Required := by
  refine priced 9999 [(357,p 0x6cd5a86ad25d528e62278c41862083102),(714,p 0x365ad44d11ce61a48841842082102),(536,p 0xd96b5133c73986922106),(1429,p 0x5ad644f1ce61a2108),(1428,p 0x4210)] ?_
  decide +kernel

theorem step34413 : Forces 14 118 11 [1,4,7,0,0,3,0,0,0,9,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x175511ce61e58841842082102),(1,p 0x5513c73987922106),(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step18313 : Forces 14 118 10 [1,4,7,0,0,3,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step34407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34408⟩, step34409⟩, True.intro⟩, step34410⟩, step34411⟩, step34412⟩, True.intro⟩, step34413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18314 : Forces 14 118 10 [1,4,7,0,0,3,0,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(145,p 0x6db55324e62278c41862083102),(1159,p 0x6d74d120e61e68841842082102),(580,p 0x5d34d11ce61a2108),(580,p 0x55344f1ce61a2108)] ?_
  decide +kernel

theorem step9131 : Forces 14 118 9 [1,4,7,0,0,3,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18308⟩, step18309⟩, True.intro⟩, step18310⟩, step18311⟩, step18312⟩, step18313⟩, step18314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3806 : Forces 14 118 8 [1,4,7,0,0,3,0,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9131
  decide +kernel

end Pure14L118
