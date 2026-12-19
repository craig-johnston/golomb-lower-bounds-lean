import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22217 : Forces 14 118 10 [3,1,0,7,0,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step22218 : Forces 14 118 10 [3,1,9,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154d11ca40c51852882942),(2,p 0x1b6d529282689e3148),(2,p 0x6d54c94a089e314a)] ?_
  decide +kernel

theorem step22219 : Forces 14 118 10 [3,1,0,7,9,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(141,p 0xdb6d9a94154c9314418834618830c2),(141,p 0xdb6d9a94154c8314418834518828c2),(281,p 0xdb6d9694154c8314398834518828c2),(423,p 0xdb6b94941344831439882c518828c2),(282,p 0x36aa64a5044631818c6)] ?_
  decide +kernel

theorem step41540 : Forces 14 118 11 [3,1,0,7,0,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step41541 : Forces 14 118 11 [3,1,10,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step41542 : Forces 14 118 11 [3,1,0,7,10,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step41543 : Forces 14 118 11 [3,1,0,7,0,9,10,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x6db6cd4a05a4e292626494834618830c2),(833,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step41544 : Forces 14 118 11 [3,1,0,7,0,9,0,5,10,0,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(595,p 0x6d9294914a41320e61a314824418820c2),(119,p 0x36b94a49320e61a314824418820c2),(239,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step41545 : Forces 14 118 11 [3,1,0,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79669 : Forces 14 118 12 [3,1,0,7,0,9,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79670 : Forces 14 118 12 [3,1,11,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step79671 : Forces 14 118 12 [3,1,0,7,11,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step79672 : Forces 14 118 12 [3,1,0,7,0,9,11,5,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step79673 : Forces 14 118 12 [3,1,0,7,0,9,0,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79674 : Forces 14 118 12 [3,1,0,7,0,9,0,5,0,11,10,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41546 : Forces 14 118 11 [3,1,0,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79670⟩, True.intro⟩, step79671⟩, True.intro⟩, step79672⟩, True.intro⟩, step79673⟩, step79674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22220 : Forces 14 118 10 [3,1,0,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41541⟩, True.intro⟩, step41542⟩, True.intro⟩, step41543⟩, True.intro⟩, step41544⟩, step41545⟩, step41546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41547 : Forces 14 118 11 [3,1,0,7,0,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step41548 : Forces 14 118 11 [3,1,10,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step41549 : Forces 14 118 11 [3,1,0,7,10,0,9,5,0,0,0,6,2] [] Required := by
  refine priced 102 [(5,p 0x6db6cb4a0524e4c831441882c518828c2),(5,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0x6db54a4a04a4e44731431882c518828c2),(1,p 0x6d54c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step41550 : Forces 14 118 11 [3,1,0,7,0,10,9,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x6db6cd4a05a4e292626494834618830c2),(833,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step41551 : Forces 14 118 11 [3,1,0,7,0,0,9,5,10,0,0,6,2] [] Required := by
  refine priced 9999 [(78,p 0x6db35491aa40b51caa6494834618830c2),(78,p 0x6db35491aa40b51caa6414834618828c2),(547,p 0x6db354916a40a51c9a239482c518828c2),(547,p 0x1b5ca52489a314824418820c2)] ?_
  decide +kernel

theorem step41552 : Forces 14 118 11 [3,1,0,7,0,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c9a2394834518828c2),(1,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step79675 : Forces 14 118 12 [3,1,0,7,0,0,9,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step79676 : Forces 14 118 12 [3,1,11,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step79677 : Forces 14 118 12 [3,1,0,7,11,0,9,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step127819 : Forces 14 118 13 [3,1,0,7,0,11,9,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127820 : Forces 14 118 13 [3,1,12,7,0,11,9,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127821 : Forces 14 118 13 [3,1,0,7,12,11,9,5,0,0,10,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d96940a49c4a4c34518828c2),(172,p 0x36b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step158205 : Forces 14 118 14 [3,1,0,7,0,11,9,5,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158206 : Forces 14 118 14 [3,1,13,7,0,11,9,5,12,0,10,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step158207 : Forces 14 118 14 [3,1,0,7,13,11,9,5,12,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step158208 : Forces 14 118 14 [3,1,0,7,0,11,9,5,12,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step127822 : Forces 14 118 13 [3,1,0,7,0,11,9,5,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step158205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158206⟩, True.intro⟩, step158207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127823 : Forces 14 118 13 [3,1,0,7,0,11,9,5,0,12,10,6,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step79678 : Forces 14 118 12 [3,1,0,7,0,11,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step127819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127820⟩, True.intro⟩, step127821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127822⟩, step127823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79679 : Forces 14 118 12 [3,1,0,7,0,0,9,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79680 : Forces 14 118 12 [3,1,0,7,0,0,9,5,0,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0xd96940a49c9a2394834518828c2),(1,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step41553 : Forces 14 118 11 [3,1,0,7,0,0,9,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79676⟩, True.intro⟩, step79677⟩, step79678⟩, True.intro⟩, True.intro⟩, step79679⟩, step79680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22221 : Forces 14 118 10 [3,1,0,7,0,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41548⟩, True.intro⟩, step41549⟩, step41550⟩, True.intro⟩, True.intro⟩, step41551⟩, step41552⟩, step41553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41554 : Forces 14 118 11 [3,1,0,7,0,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step41555 : Forces 14 118 11 [3,1,10,7,0,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step41556 : Forces 14 118 11 [3,1,0,7,10,0,0,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db314916a4154c831439882c518828c2),(417,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step41557 : Forces 14 118 11 [3,1,0,7,0,10,0,5,9,0,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(595,p 0x6d9294914a41320e61a314824418820c2),(119,p 0x36b94a49320e61a314824418820c2),(239,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step41558 : Forces 14 118 11 [3,1,0,7,0,0,10,5,9,0,0,6,2] [] Required := by
  refine priced 9999 [(78,p 0x6db35491aa40b51caa6494834618830c2),(78,p 0x6db35491aa40b51caa6414834618828c2),(547,p 0x6db354916a40a51c9a239482c518828c2),(547,p 0x1b5ca52489a314824418820c2)] ?_
  decide +kernel

theorem step41559 : Forces 14 118 11 [3,1,0,7,0,0,0,5,9,10,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aaa2394834518828c2),(454,p 0x6cd5a86ad22d682a9a2394834518828c2),(455,p 0x3c631818c6)] ?_
  decide +kernel

theorem step79681 : Forces 14 118 12 [3,1,0,7,0,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step79682 : Forces 14 118 12 [3,1,11,7,0,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step79683 : Forces 14 118 12 [3,1,0,7,11,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step79684 : Forces 14 118 12 [3,1,0,7,0,11,0,5,9,0,10,6,2] [] Required := by
  refine priced 9998 [(133,p 0x1b35491aa41728e626414834618830c2),(400,p 0x1b35491aa41524e626414834618828c2),(400,p 0x19294914a41320e61a314824418820c2),(267,p 0xb94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step79685 : Forces 14 118 12 [3,1,0,7,0,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step79686 : Forces 14 118 12 [3,1,0,7,0,0,0,5,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step41560 : Forces 14 118 11 [3,1,0,7,0,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step79681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79682⟩, True.intro⟩, step79683⟩, step79684⟩, step79685⟩, True.intro⟩, True.intro⟩, step79686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22222 : Forces 14 118 10 [3,1,0,7,0,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step41554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41555⟩, True.intro⟩, step41556⟩, step41557⟩, step41558⟩, True.intro⟩, True.intro⟩, step41559⟩, step41560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22223 : Forces 14 118 10 [3,1,0,7,0,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step41561 : Forces 14 118 11 [3,1,0,7,0,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step41562 : Forces 14 118 11 [3,1,10,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step41563 : Forces 14 118 11 [3,1,0,7,10,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step79687 : Forces 14 118 12 [3,1,0,7,0,10,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79688 : Forces 14 118 12 [3,1,11,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79689 : Forces 14 118 12 [3,1,0,7,11,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(444,p 0x1b6cd4a0a92730939441c834618830c2),(223,p 0x1b5ca4a0992730839439c82c518828c2),(444,p 0xdaa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step127824 : Forces 14 118 13 [3,1,0,7,0,10,11,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step127825 : Forces 14 118 13 [3,1,12,7,0,10,11,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step158209 : Forces 14 118 14 [3,1,0,7,12,10,11,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158210 : Forces 14 118 14 [3,1,13,7,12,10,11,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158211 : Forces 14 118 14 [3,1,0,7,12,10,11,5,13,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158212 : Forces 14 118 14 [3,1,0,7,12,10,11,5,0,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step127826 : Forces 14 118 13 [3,1,0,7,12,10,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158211⟩, step158212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127827 : Forces 14 118 13 [3,1,0,7,0,10,11,5,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step127828 : Forces 14 118 13 [3,1,0,7,0,10,11,5,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step79690 : Forces 14 118 12 [3,1,0,7,0,10,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step127824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127825⟩, True.intro⟩, step127826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127827⟩, step127828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127829 : Forces 14 118 13 [3,1,0,7,0,10,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127830 : Forces 14 118 13 [3,1,12,7,0,10,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127831 : Forces 14 118 13 [3,1,0,7,12,10,0,5,11,0,9,6,2] [] Required := by
  refine priced 42 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1729492641cc24418820c2)] ?_
  decide +kernel

theorem step127832 : Forces 14 118 13 [3,1,0,7,0,10,12,5,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step127833 : Forces 14 118 13 [3,1,0,7,0,10,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79691 : Forces 14 118 12 [3,1,0,7,0,10,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step127829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127830⟩, True.intro⟩, step127831⟩, True.intro⟩, step127832⟩, True.intro⟩, True.intro⟩, step127833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79692 : Forces 14 118 12 [3,1,0,7,0,10,0,5,0,11,9,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41564 : Forces 14 118 11 [3,1,0,7,0,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step79687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79688⟩, True.intro⟩, step79689⟩, True.intro⟩, step79690⟩, True.intro⟩, step79691⟩, step79692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41565 : Forces 14 118 11 [3,1,0,7,0,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step41566 : Forces 14 118 11 [3,1,0,7,0,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step41567 : Forces 14 118 11 [3,1,0,7,0,0,0,5,0,10,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b2d282a9a2394834518828c2),(1,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step22224 : Forces 14 118 10 [3,1,0,7,0,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step41561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41562⟩, True.intro⟩, step41563⟩, step41564⟩, step41565⟩, True.intro⟩, step41566⟩, step41567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12034 : Forces 14 118 9 [3,1,0,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step22217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22218⟩, True.intro⟩, step22219⟩, step22220⟩, step22221⟩, True.intro⟩, step22222⟩, step22223⟩, step22224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5166 : Forces 14 118 8 [3,1,0,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12034
  decide +kernel

end Pure14L118
