import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11113 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38834 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step38835 : Forces 14 118 11 [1,8,7,10,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step73925 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73926 : Forces 14 118 12 [1,8,7,11,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73927 : Forces 14 118 12 [1,8,7,0,10,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step73928 : Forces 14 118 12 [1,8,7,0,10,4,0,6,11,0,0,3,2] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488e41862083102),(334,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step121351 : Forces 14 118 13 [1,8,7,0,10,4,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121352 : Forces 14 118 13 [1,8,7,12,10,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121353 : Forces 14 118 13 [1,8,7,0,10,4,12,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121354 : Forces 14 118 13 [1,8,7,0,10,4,0,6,12,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step121355 : Forces 14 118 13 [1,8,7,0,10,4,0,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73929 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121352⟩, True.intro⟩, True.intro⟩, step121353⟩, True.intro⟩, step121354⟩, True.intro⟩, step121355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73930 : Forces 14 118 12 [1,8,7,0,10,4,0,6,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38836 : Forces 14 118 11 [1,8,7,0,10,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73926⟩, True.intro⟩, True.intro⟩, step73927⟩, True.intro⟩, step73928⟩, step73929⟩, step73930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38837 : Forces 14 118 11 [1,8,7,0,0,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step38838 : Forces 14 118 11 [1,8,7,0,0,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step73931 : Forces 14 118 12 [1,8,7,0,0,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73932 : Forces 14 118 12 [1,8,7,11,0,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 10001 [(294,p 0x366ad46cd4a0a94731320a40e51862883142),(294,p 0xd9ab51529282649cc3c62902946),(294,p 0x6cd5a8a94941320e61a3148),(589,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step73933 : Forces 14 118 12 [1,8,7,0,11,4,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73934 : Forces 14 118 12 [1,8,7,0,0,4,11,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step121356 : Forces 14 118 13 [1,8,7,0,0,4,0,6,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121357 : Forces 14 118 13 [1,8,7,12,0,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step121358 : Forces 14 118 13 [1,8,7,0,12,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121359 : Forces 14 118 13 [1,8,7,0,0,4,12,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121360 : Forces 14 118 13 [1,8,7,0,0,4,0,6,11,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73935 : Forces 14 118 12 [1,8,7,0,0,4,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121357⟩, step121358⟩, True.intro⟩, step121359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73936 : Forces 14 118 12 [1,8,7,0,0,4,0,6,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38839 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73932⟩, step73933⟩, True.intro⟩, step73934⟩, True.intro⟩, step73935⟩, True.intro⟩, step73936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38840 : Forces 14 118 11 [1,8,7,0,0,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20893 : Forces 14 118 10 [1,8,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38835⟩, step38836⟩, True.intro⟩, step38837⟩, True.intro⟩, step38838⟩, step38839⟩, step38840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11114 : Forces 14 118 9 [1,8,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20893
  decide +kernel

theorem step11115 : Forces 14 118 9 [1,0,7,8,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step20894 : Forces 14 118 10 [1,0,7,0,8,4,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73937 : Forces 14 118 12 [1,9,7,0,8,4,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73938 : Forces 14 118 12 [1,9,7,11,8,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73939 : Forces 14 118 12 [1,9,7,0,8,4,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73940 : Forces 14 118 12 [1,9,7,0,8,4,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step154810 : Forces 14 118 14 [1,9,7,0,8,4,0,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154811 : Forces 14 118 14 [1,9,7,13,8,4,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154812 : Forces 14 118 14 [1,9,7,0,8,4,13,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step154813 : Forces 14 118 14 [1,9,7,0,8,4,0,6,13,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step154814 : Forces 14 118 14 [1,9,7,0,8,4,0,6,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121361 : Forces 14 118 13 [1,9,7,0,8,4,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step154810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154811⟩, True.intro⟩, True.intro⟩, step154812⟩, True.intro⟩, step154813⟩, True.intro⟩, step154814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73941 : Forces 14 118 12 [1,9,7,0,8,4,0,6,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step121361
  decide +kernel

theorem step73942 : Forces 14 118 12 [1,9,7,0,8,4,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38841 : Forces 14 118 11 [1,9,7,0,8,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73938⟩, True.intro⟩, True.intro⟩, step73939⟩, True.intro⟩, step73940⟩, step73941⟩, step73942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20895 : Forces 14 118 10 [1,9,7,0,8,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38841
  decide +kernel

theorem step20896 : Forces 14 118 10 [1,0,7,9,8,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20897 : Forces 14 118 10 [1,0,7,0,8,4,9,6,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20898 : Forces 14 118 10 [1,0,7,0,8,4,0,6,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20899 : Forces 14 118 10 [1,0,7,0,8,4,0,6,0,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20900 : Forces 14 118 10 [1,0,7,0,8,4,0,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step11116 : Forces 14 118 9 [1,0,7,0,8,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20895⟩, True.intro⟩, step20896⟩, True.intro⟩, True.intro⟩, step20897⟩, True.intro⟩, step20898⟩, step20899⟩, step20900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11117 : Forces 14 118 9 [1,0,7,0,0,4,8,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step20901 : Forces 14 118 10 [1,0,7,0,0,4,0,6,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f1883162882),(2,p 0xdb6529229482641cc3cd1083122082),(2,p 0x6ca52888e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73943 : Forces 14 118 12 [1,9,7,0,0,4,0,6,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step121362 : Forces 14 118 13 [1,9,7,11,0,4,0,6,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121363 : Forces 14 118 13 [1,9,7,11,12,4,0,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121364 : Forces 14 118 13 [1,9,7,11,0,4,12,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step121365 : Forces 14 118 13 [1,9,7,11,0,4,0,6,8,12,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(454,p 0x1b356a2649cc3c62902946),(455,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step121366 : Forces 14 118 13 [1,9,7,11,0,4,0,6,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73944 : Forces 14 118 12 [1,9,7,11,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step121362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121363⟩, True.intro⟩, step121364⟩, True.intro⟩, True.intro⟩, step121365⟩, step121366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73945 : Forces 14 118 12 [1,9,7,0,11,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488e41862083102),(334,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step73946 : Forces 14 118 12 [1,9,7,0,0,4,11,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73947 : Forces 14 118 12 [1,9,7,0,0,4,0,6,8,11,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x366ad435691ab41528e62678c41862083102),(217,p 0x366ad4356916b41528e62268c41842082102),(435,p 0xd9ab51320e61e68841842082102)] ?_
  decide +kernel

theorem step73948 : Forces 14 118 12 [1,9,7,0,0,4,0,6,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38842 : Forces 14 118 11 [1,9,7,0,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73944⟩, step73945⟩, True.intro⟩, step73946⟩, True.intro⟩, True.intro⟩, step73947⟩, step73948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20902 : Forces 14 118 10 [1,9,7,0,0,4,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38842
  decide +kernel

theorem step20903 : Forces 14 118 10 [1,0,7,9,0,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d4914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step20904 : Forces 14 118 10 [1,0,7,0,9,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20905 : Forces 14 118 10 [1,0,7,0,0,4,9,6,8,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20906 : Forces 14 118 10 [1,0,7,0,0,4,0,6,8,9,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20907 : Forces 14 118 10 [1,0,7,0,0,4,0,6,8,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step11118 : Forces 14 118 9 [1,0,7,0,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20902⟩, True.intro⟩, step20903⟩, step20904⟩, True.intro⟩, step20905⟩, True.intro⟩, True.intro⟩, step20906⟩, step20907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20908 : Forces 14 118 10 [1,0,7,0,0,4,0,6,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73949 : Forces 14 118 12 [1,9,7,0,0,4,0,6,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73950 : Forces 14 118 12 [1,9,7,11,0,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 10001 [(294,p 0x366ad46cd4a0a94731320a40e51862883142),(294,p 0xd9ab51529282649cc3c62902946),(294,p 0x6cd5a8a94941320e61a3148),(589,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step121367 : Forces 14 118 13 [1,9,7,0,11,4,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121368 : Forces 14 118 13 [1,9,7,12,11,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121369 : Forces 14 118 13 [1,9,7,0,11,4,12,6,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121370 : Forces 14 118 13 [1,9,7,0,11,4,0,6,12,8,0,3,2] [] Required := by
  refine priced 10002 [(185,p 0x1b356a1ab48d5a0a94730a39488e41862083102),(556,p 0x1b356a1ab48d5a0a94730939468c41862083102),(185,p 0x1b356a2641cc1ce5162106)] ?_
  decide +kernel

theorem step121371 : Forces 14 118 13 [1,9,7,0,11,4,0,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73951 : Forces 14 118 12 [1,9,7,0,11,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step121367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121368⟩, True.intro⟩, True.intro⟩, step121369⟩, True.intro⟩, step121370⟩, True.intro⟩, step121371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73952 : Forces 14 118 12 [1,9,7,0,0,4,11,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step73953 : Forces 14 118 12 [1,9,7,0,0,4,0,6,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step73954 : Forces 14 118 12 [1,9,7,0,0,4,0,6,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38843 : Forces 14 118 11 [1,9,7,0,0,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73950⟩, step73951⟩, True.intro⟩, step73952⟩, True.intro⟩, step73953⟩, True.intro⟩, step73954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20909 : Forces 14 118 10 [1,9,7,0,0,4,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38843
  decide +kernel

theorem step20910 : Forces 14 118 10 [1,0,7,9,0,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step20911 : Forces 14 118 10 [1,0,7,0,9,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20912 : Forces 14 118 10 [1,0,7,0,0,4,9,6,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20913 : Forces 14 118 10 [1,0,7,0,0,4,0,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20914 : Forces 14 118 10 [1,0,7,0,0,4,0,6,0,8,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11119 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20909⟩, True.intro⟩, step20910⟩, step20911⟩, True.intro⟩, step20912⟩, True.intro⟩, step20913⟩, True.intro⟩, step20914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11120 : Forces 14 118 9 [1,0,7,0,0,4,0,6,0,0,8,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4739 : Forces 14 118 8 [1,0,7,0,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11114⟩, True.intro⟩, step11115⟩, step11116⟩, True.intro⟩, step11117⟩, True.intro⟩, step11118⟩, step11119⟩, step11120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11121 : Forces 14 118 9 [1,0,0,7,0,4,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38844 : Forces 14 118 11 [1,8,0,7,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step38845 : Forces 14 118 11 [1,8,10,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step38846 : Forces 14 118 11 [1,8,0,7,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38847 : Forces 14 118 11 [1,8,0,7,0,4,10,6,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73955 : Forces 14 118 12 [1,8,0,7,0,4,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73956 : Forces 14 118 12 [1,8,11,7,0,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 9998 [(217,p 0x36d9aa48d520a94731320a40c51862883142),(653,p 0xdb6529229482641cc3462902946),(434,p 0x6d7294914a41320e61a3148),(435,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step73957 : Forces 14 118 12 [1,8,0,7,11,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step73958 : Forces 14 118 12 [1,8,0,7,0,4,11,6,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6529229481e394824418820c2)] ?_
  decide +kernel

theorem step73959 : Forces 14 118 12 [1,8,0,7,0,4,0,6,10,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step73960 : Forces 14 118 12 [1,8,0,7,0,4,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38848 : Forces 14 118 11 [1,8,0,7,0,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73956⟩, True.intro⟩, step73957⟩, True.intro⟩, step73958⟩, True.intro⟩, True.intro⟩, step73959⟩, step73960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38849 : Forces 14 118 11 [1,8,0,7,0,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x6cd5a8d9a941528e62641483c618830c2),(24,p 0x6cd5a8d9a941528e622414834618830c2),(217,p 0x6cd5a8d9a941524e622414834618830c2),(24,p 0x6cd5a8d9a941524e62241482c418820c2),(894,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73961 : Forces 14 118 12 [1,8,0,7,0,4,0,6,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73962 : Forces 14 118 12 [1,8,11,7,0,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 10000 [(1818,p 0x36a92941120e61a3148),(909,p 0xaa64a50447398314a),(909,p 0x94a4294a),(1819,p 0x4a52)] ?_
  decide +kernel

theorem step73963 : Forces 14 118 12 [1,8,0,7,11,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73964 : Forces 14 118 12 [1,8,0,7,0,4,11,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121372 : Forces 14 118 13 [1,8,0,7,0,4,0,6,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121373 : Forces 14 118 13 [1,8,12,7,0,4,0,6,11,0,10,3,2] [] Required := by
  refine priced 10001 [(1765,p 0xd94a49120e61a3148),(588,p 0x14a5111ce61a2948),(588,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step121374 : Forces 14 118 13 [1,8,0,7,12,4,0,6,11,0,10,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step121375 : Forces 14 118 13 [1,8,0,7,0,4,12,6,11,0,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x365a9229482239482c418820c2),(1,p 0x36529229481e314824418820c2)] ?_
  decide +kernel

theorem step121376 : Forces 14 118 13 [1,8,0,7,0,4,0,6,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73965 : Forces 14 118 12 [1,8,0,7,0,4,0,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step121372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121373⟩, True.intro⟩, step121374⟩, True.intro⟩, step121375⟩, True.intro⟩, True.intro⟩, step121376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73966 : Forces 14 118 12 [1,8,0,7,0,4,0,6,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38850 : Forces 14 118 11 [1,8,0,7,0,4,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step73961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73962⟩, True.intro⟩, step73963⟩, True.intro⟩, step73964⟩, True.intro⟩, step73965⟩, step73966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20915 : Forces 14 118 10 [1,8,0,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38845⟩, True.intro⟩, step38846⟩, True.intro⟩, step38847⟩, True.intro⟩, step38848⟩, step38849⟩, step38850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11122 : Forces 14 118 9 [1,8,0,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20915
  decide +kernel

theorem step11123 : Forces 14 118 9 [1,0,8,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step11124 : Forces 14 118 9 [1,0,0,7,8,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11125 : Forces 14 118 9 [1,0,0,7,0,4,8,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step20916 : Forces 14 118 10 [1,0,0,7,0,4,0,6,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73967 : Forces 14 118 12 [1,9,0,7,0,4,0,6,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73968 : Forces 14 118 12 [1,9,11,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 5002 [(213,p 0x36d9aa48d520a94731320a40c51862883142),(319,p 0xdb6529229482649cc3462902946),(53,p 0x36a94a49324e61a3148)] ?_
  decide +kernel

theorem step73969 : Forces 14 118 12 [1,9,0,7,11,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step73970 : Forces 14 118 12 [1,9,0,7,0,4,11,6,8,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6529229481e394824418820c2)] ?_
  decide +kernel

theorem step73971 : Forces 14 118 12 [1,9,0,7,0,4,0,6,8,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step73972 : Forces 14 118 12 [1,9,0,7,0,4,0,6,8,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step38851 : Forces 14 118 11 [1,9,0,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step73967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73968⟩, True.intro⟩, step73969⟩, True.intro⟩, step73970⟩, True.intro⟩, True.intro⟩, step73971⟩, step73972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20917 : Forces 14 118 10 [1,9,0,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38851
  decide +kernel

theorem step20918 : Forces 14 118 10 [1,0,9,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d4914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step20919 : Forces 14 118 10 [1,0,0,7,9,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a41524e61072873906962882),(217,p 0x36529444739838e1882)] ?_
  decide +kernel

theorem step20920 : Forces 14 118 10 [1,0,0,7,0,4,9,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20921 : Forces 14 118 10 [1,0,0,7,0,4,0,6,8,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x1b356a2641cc3c62904922082)] ?_
  decide +kernel

theorem step20922 : Forces 14 118 10 [1,0,0,7,0,4,0,6,8,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step11126 : Forces 14 118 9 [1,0,0,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20917⟩, step20918⟩, True.intro⟩, step20919⟩, True.intro⟩, step20920⟩, True.intro⟩, True.intro⟩, step20921⟩, step20922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11127 : Forces 14 118 9 [1,0,0,7,0,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step20923 : Forces 14 118 10 [1,0,0,7,0,4,0,6,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121377 : Forces 14 118 13 [1,9,0,7,0,4,0,6,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step121378 : Forces 14 118 13 [1,9,12,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1765,p 0x36a92941120e61a3148),(588,p 0x2a99294111ce61a2948),(588,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step121379 : Forces 14 118 13 [1,9,0,7,12,4,0,6,0,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a0992730839441c834618830c2),(1,p 0x1b6cb4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step121380 : Forces 14 118 13 [1,9,0,7,0,4,12,6,0,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a04a4e252622414834418820c2),(2,p 0xdaa4a5025271e314824418820c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step170724 : Forces 14 118 15 [1,9,0,7,0,4,0,6,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179279 : Forces 14 118 16 [1,9,14,7,0,4,0,6,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179280 : Forces 14 118 16 [1,9,14,7,15,4,0,6,12,0,8,3,2] [] Required := by
  refine priced 10000 [(714,p 0xd9aa48d520992730839441c8),(715,p 0x2d4a2241cc)] ?_
  decide +kernel

theorem step179281 : Forces 14 118 16 [1,9,14,7,0,4,15,6,12,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step179282 : Forces 14 118 16 [1,9,14,7,0,4,0,6,12,15,8,3,2] [] Required := by
  refine collision 1 3 9 11 23 ?_
  decide +kernel

theorem step170725 : Forces 14 118 15 [1,9,14,7,0,4,0,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179280⟩, True.intro⟩, step179281⟩, True.intro⟩, True.intro⟩, step179282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170726 : Forces 14 118 15 [1,9,0,7,14,4,0,6,12,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step170727 : Forces 14 118 15 [1,9,0,7,0,4,14,6,12,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step170728 : Forces 14 118 15 [1,9,0,7,0,4,0,6,12,14,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step154815 : Forces 14 118 14 [1,9,0,7,0,4,0,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step170724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170725⟩, True.intro⟩, step170726⟩, True.intro⟩, step170727⟩, True.intro⟩, True.intro⟩, step170728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121381 : Forces 14 118 13 [1,9,0,7,0,4,0,6,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154815
  decide +kernel

theorem step121382 : Forces 14 118 13 [1,9,0,7,0,4,0,6,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step73973 : Forces 14 118 12 [1,9,0,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step121377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121378⟩, True.intro⟩, step121379⟩, True.intro⟩, step121380⟩, True.intro⟩, step121381⟩, step121382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38852 : Forces 14 118 11 [1,9,0,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73973
  decide +kernel

theorem step20924 : Forces 14 118 10 [1,9,0,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step38852
  decide +kernel

theorem step20925 : Forces 14 118 10 [1,0,9,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step20926 : Forces 14 118 10 [1,0,0,7,9,4,0,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step20927 : Forces 14 118 10 [1,0,0,7,0,4,9,6,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step20928 : Forces 14 118 10 [1,0,0,7,0,4,0,6,9,0,8,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20929 : Forces 14 118 10 [1,0,0,7,0,4,0,6,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11128 : Forces 14 118 9 [1,0,0,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step20923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20924⟩, step20925⟩, True.intro⟩, step20926⟩, True.intro⟩, step20927⟩, True.intro⟩, step20928⟩, step20929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4740 : Forces 14 118 8 [1,0,0,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11122⟩, step11123⟩, True.intro⟩, step11124⟩, True.intro⟩, step11125⟩, True.intro⟩, step11126⟩, step11127⟩, step11128⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
