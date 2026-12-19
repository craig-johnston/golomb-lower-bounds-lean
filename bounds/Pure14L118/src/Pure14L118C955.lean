import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11781 : Forces 14 118 9 [1,0,7,0,6,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41016 : Forces 14 118 11 [1,8,7,0,6,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step41017 : Forces 14 118 11 [1,8,7,10,6,0,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step41018 : Forces 14 118 11 [1,8,7,0,6,10,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step79020 : Forces 14 118 12 [1,8,7,0,6,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79021 : Forces 14 118 12 [1,8,7,11,6,0,10,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127372 : Forces 14 118 13 [1,8,7,0,6,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127373 : Forces 14 118 13 [1,8,7,12,6,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step158081 : Forces 14 118 14 [1,8,7,0,6,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158082 : Forces 14 118 14 [1,8,7,13,6,11,10,12,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step158083 : Forces 14 118 14 [1,8,7,0,6,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158084 : Forces 14 118 14 [1,8,7,0,6,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127374 : Forces 14 118 13 [1,8,7,0,6,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158083⟩, True.intro⟩, step158084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127375 : Forces 14 118 13 [1,8,7,0,6,11,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127376 : Forces 14 118 13 [1,8,7,0,6,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79022 : Forces 14 118 12 [1,8,7,0,6,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127374⟩, step127375⟩, True.intro⟩, step127376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79023 : Forces 14 118 12 [1,8,7,0,6,0,10,11,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step79024 : Forces 14 118 12 [1,8,7,0,6,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79025 : Forces 14 118 12 [1,8,7,0,6,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41019 : Forces 14 118 11 [1,8,7,0,6,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79021⟩, True.intro⟩, step79022⟩, True.intro⟩, step79023⟩, step79024⟩, True.intro⟩, step79025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79026 : Forces 14 118 12 [1,8,7,0,6,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79027 : Forces 14 118 12 [1,8,7,11,6,0,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127377 : Forces 14 118 13 [1,8,7,0,6,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127378 : Forces 14 118 13 [1,8,7,12,6,11,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158085 : Forces 14 118 14 [1,8,7,0,6,11,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158086 : Forces 14 118 14 [1,8,7,13,6,11,12,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step158087 : Forces 14 118 14 [1,8,7,0,6,11,12,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158088 : Forces 14 118 14 [1,8,7,0,6,11,12,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127379 : Forces 14 118 13 [1,8,7,0,6,11,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158087⟩, True.intro⟩, step158088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127380 : Forces 14 118 13 [1,8,7,0,6,11,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127381 : Forces 14 118 13 [1,8,7,0,6,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79028 : Forces 14 118 12 [1,8,7,0,6,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127378⟩, True.intro⟩, True.intro⟩, step127379⟩, True.intro⟩, step127380⟩, True.intro⟩, step127381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79029 : Forces 14 118 12 [1,8,7,0,6,0,11,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step79030 : Forces 14 118 12 [1,8,7,0,6,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79031 : Forces 14 118 12 [1,8,7,0,6,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41020 : Forces 14 118 11 [1,8,7,0,6,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79027⟩, True.intro⟩, step79028⟩, step79029⟩, True.intro⟩, step79030⟩, True.intro⟩, step79031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41021 : Forces 14 118 11 [1,8,7,0,6,0,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step41022 : Forces 14 118 11 [1,8,7,0,6,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21937 : Forces 14 118 10 [1,8,7,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41017⟩, True.intro⟩, step41018⟩, step41019⟩, step41020⟩, step41021⟩, True.intro⟩, step41022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11782 : Forces 14 118 9 [1,8,7,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21937
  decide +kernel

theorem step11783 : Forces 14 118 9 [1,0,7,8,6,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21938 : Forces 14 118 10 [1,0,7,0,6,8,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79032 : Forces 14 118 12 [1,9,7,0,6,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step79033 : Forces 14 118 12 [1,9,7,11,6,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step79034 : Forces 14 118 12 [1,9,7,0,6,8,11,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(83,p 0x366ad46db290714830a41478e41862083102),(667,p 0x366ad46d5290712830841478c41852082902),(500,p 0x6cd5a8aaa420e2106162106)] ?_
  decide +kernel

theorem step127382 : Forces 14 118 13 [1,9,7,0,6,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127383 : Forces 14 118 13 [1,9,7,12,6,8,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158089 : Forces 14 118 14 [1,9,7,0,6,8,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158090 : Forces 14 118 14 [1,9,7,13,6,8,12,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step158091 : Forces 14 118 14 [1,9,7,0,6,8,12,11,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158092 : Forces 14 118 14 [1,9,7,0,6,8,12,11,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step127384 : Forces 14 118 13 [1,9,7,0,6,8,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158091⟩, True.intro⟩, step158092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127385 : Forces 14 118 13 [1,9,7,0,6,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127386 : Forces 14 118 13 [1,9,7,0,6,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79035 : Forces 14 118 12 [1,9,7,0,6,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127383⟩, True.intro⟩, True.intro⟩, step127384⟩, True.intro⟩, step127385⟩, True.intro⟩, step127386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79036 : Forces 14 118 12 [1,9,7,0,6,8,0,0,11,4,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x366ad4356936a94730939478c41852082902),(5,p 0x366ad435692ea92730839478c41852082902),(2,p 0x366ad435692aa90730839468a41842082102)] ?_
  decide +kernel

theorem step79037 : Forces 14 118 12 [1,9,7,0,6,8,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41023 : Forces 14 118 11 [1,9,7,0,6,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79033⟩, True.intro⟩, True.intro⟩, step79034⟩, step79035⟩, step79036⟩, True.intro⟩, step79037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21939 : Forces 14 118 10 [1,9,7,0,6,8,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41023
  decide +kernel

theorem step21940 : Forces 14 118 10 [1,0,7,9,6,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21941 : Forces 14 118 10 [1,0,7,0,6,8,9,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21942 : Forces 14 118 10 [1,0,7,0,6,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21943 : Forces 14 118 10 [1,0,7,0,6,8,0,0,9,4,0,3,2] [] Required := by
  refine priced 10004 [(192,p 0x6cd5a86ad26d524e610728f1883162882),(577,p 0x6cd5a86ad25d524e610728f1883162882),(193,p 0x6cd5a86ad25d524e610728d1883122082)] ?_
  decide +kernel

theorem step21944 : Forces 14 118 10 [1,0,7,0,6,8,0,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step11784 : Forces 14 118 9 [1,0,7,0,6,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21939⟩, True.intro⟩, step21940⟩, True.intro⟩, True.intro⟩, step21941⟩, step21942⟩, step21943⟩, True.intro⟩, step21944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21945 : Forces 14 118 10 [1,0,7,0,6,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79038 : Forces 14 118 12 [1,9,7,0,6,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79039 : Forces 14 118 12 [1,9,7,11,6,0,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step79040 : Forces 14 118 12 [1,9,7,0,6,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step127387 : Forces 14 118 13 [1,9,7,0,6,0,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127388 : Forces 14 118 13 [1,9,7,12,6,0,8,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step158093 : Forces 14 118 14 [1,9,7,0,6,12,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158094 : Forces 14 118 14 [1,9,7,13,6,12,8,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158095 : Forces 14 118 14 [1,9,7,0,6,12,8,11,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158096 : Forces 14 118 14 [1,9,7,0,6,12,8,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127389 : Forces 14 118 13 [1,9,7,0,6,12,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158095⟩, True.intro⟩, step158096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127390 : Forces 14 118 13 [1,9,7,0,6,0,8,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127391 : Forces 14 118 13 [1,9,7,0,6,0,8,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79041 : Forces 14 118 12 [1,9,7,0,6,0,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127388⟩, True.intro⟩, step127389⟩, True.intro⟩, True.intro⟩, step127390⟩, True.intro⟩, step127391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79042 : Forces 14 118 12 [1,9,7,0,6,0,8,0,11,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step79043 : Forces 14 118 12 [1,9,7,0,6,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41024 : Forces 14 118 11 [1,9,7,0,6,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79039⟩, True.intro⟩, step79040⟩, True.intro⟩, step79041⟩, step79042⟩, True.intro⟩, step79043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21946 : Forces 14 118 10 [1,9,7,0,6,0,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41024
  decide +kernel

theorem step21947 : Forces 14 118 10 [1,0,7,9,6,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21948 : Forces 14 118 10 [1,0,7,0,6,9,8,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21949 : Forces 14 118 10 [1,0,7,0,6,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21950 : Forces 14 118 10 [1,0,7,0,6,0,8,0,9,4,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21951 : Forces 14 118 10 [1,0,7,0,6,0,8,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f1883162882),(2,p 0x1554941c88e628d1083122082),(2,p 0x4d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11785 : Forces 14 118 9 [1,0,7,0,6,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21946⟩, True.intro⟩, step21947⟩, True.intro⟩, step21948⟩, True.intro⟩, step21949⟩, step21950⟩, True.intro⟩, step21951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21952 : Forces 14 118 10 [1,0,7,0,6,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79044 : Forces 14 118 12 [1,9,7,0,6,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79045 : Forces 14 118 12 [1,9,7,11,6,0,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step79046 : Forces 14 118 12 [1,9,7,0,6,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step127392 : Forces 14 118 13 [1,9,7,0,6,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127393 : Forces 14 118 13 [1,9,7,12,6,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step158097 : Forces 14 118 14 [1,9,7,0,6,12,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158098 : Forces 14 118 14 [1,9,7,13,6,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158099 : Forces 14 118 14 [1,9,7,0,6,12,11,8,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158100 : Forces 14 118 14 [1,9,7,0,6,12,11,8,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127394 : Forces 14 118 13 [1,9,7,0,6,12,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158099⟩, True.intro⟩, step158100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127395 : Forces 14 118 13 [1,9,7,0,6,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127396 : Forces 14 118 13 [1,9,7,0,6,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79047 : Forces 14 118 12 [1,9,7,0,6,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127393⟩, True.intro⟩, step127394⟩, True.intro⟩, True.intro⟩, step127395⟩, True.intro⟩, step127396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79048 : Forces 14 118 12 [1,9,7,0,6,0,0,8,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step79049 : Forces 14 118 12 [1,9,7,0,6,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41025 : Forces 14 118 11 [1,9,7,0,6,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79045⟩, True.intro⟩, step79046⟩, step79047⟩, True.intro⟩, step79048⟩, True.intro⟩, step79049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21953 : Forces 14 118 10 [1,9,7,0,6,0,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41025
  decide +kernel

theorem step21954 : Forces 14 118 10 [1,0,7,9,6,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21955 : Forces 14 118 10 [1,0,7,0,6,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21956 : Forces 14 118 10 [1,0,7,0,6,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21957 : Forces 14 118 10 [1,0,7,0,6,0,0,8,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step21958 : Forces 14 118 10 [1,0,7,0,6,0,0,8,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11786 : Forces 14 118 9 [1,0,7,0,6,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21953⟩, True.intro⟩, step21954⟩, True.intro⟩, step21955⟩, step21956⟩, True.intro⟩, step21957⟩, True.intro⟩, step21958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11787 : Forces 14 118 9 [1,0,7,0,6,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step11788 : Forces 14 118 9 [1,0,7,0,6,0,0,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f1883162882),(2,p 0x2aaa688e628d1083122082),(2,p 0x9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4959 : Forces 14 118 8 [1,0,7,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11782⟩, True.intro⟩, step11783⟩, True.intro⟩, step11784⟩, step11785⟩, step11786⟩, step11787⟩, True.intro⟩, step11788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4960 : Forces 14 118 8 [1,0,0,7,6,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(851,p 0x1b356a36baa99062873106962882),(106,p 0x1b356a2eaa289062873106962882),(107,p 0x1b356a268a278e628631048e1882)] ?_
  decide +kernel

theorem step11789 : Forces 14 118 9 [1,0,0,0,6,7,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc20e51e6962882),(2,p 0x1b356a2aaa641cc1ce51a4922082),(2,p 0x1ab5934d11ce61238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41026 : Forces 14 118 11 [1,8,0,0,6,7,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step79050 : Forces 14 118 12 [1,8,10,0,6,7,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step79051 : Forces 14 118 12 [1,8,10,11,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step79052 : Forces 14 118 12 [1,8,10,0,6,7,11,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step79053 : Forces 14 118 12 [1,8,10,0,6,7,0,11,0,4,0,3,2] [] Required := by
  refine priced 9995 [(339,p 0x366ad46cd4a0a94730939488e41862083102),(169,p 0x366ad46cc4a0a94730839478c41862083102),(678,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step79054 : Forces 14 118 12 [1,8,10,0,6,7,0,0,11,4,0,3,2] [] Required := by
  refine priced 10001 [(180,p 0x366ad4356936a94730939478c41852082902),(721,p 0x366ad435692ea92730839478c41852082902),(90,p 0x366ad42d692688e73073942108)] ?_
  decide +kernel

theorem step79055 : Forces 14 118 12 [1,8,10,0,6,7,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41027 : Forces 14 118 11 [1,8,10,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79051⟩, True.intro⟩, True.intro⟩, step79052⟩, step79053⟩, step79054⟩, True.intro⟩, step79055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41028 : Forces 14 118 11 [1,8,0,10,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step41029 : Forces 14 118 11 [1,8,0,0,6,7,10,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(83,p 0x6cd5a8db6520e29061482913c618830c2),(250,p 0x6cd5a8dae520e290610828f34518828c2),(334,p 0x6cd5a8daa520e250610828f34518828c2),(583,p 0x366ad4555210710830d24318818c2)] ?_
  decide +kernel

theorem step41030 : Forces 14 118 11 [1,8,0,0,6,7,0,10,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d9a941528e612729134618830c2),(151,p 0x6cd5a8a94941320e610728d2c418820c2),(51,p 0x6cd5a8a94941120e60e728d2c418820c2),(555,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step41031 : Forces 14 118 11 [1,8,0,0,6,7,0,0,10,4,0,3,2] [] Required := by
  refine priced 9997 [(265,p 0x6cd5a86ad26d528e610728f34518828c2),(634,p 0x6cd5a86ad25d524e610728f34518828c2),(53,p 0x6cd5a86ad25511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step41032 : Forces 14 118 11 [1,8,0,0,6,7,0,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step21959 : Forces 14 118 10 [1,8,0,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41027⟩, step41028⟩, True.intro⟩, True.intro⟩, step41029⟩, step41030⟩, step41031⟩, True.intro⟩, step41032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11790 : Forces 14 118 9 [1,8,0,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21959
  decide +kernel

theorem step11791 : Forces 14 118 9 [1,0,8,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9ab51b6d528e612728f1c831a3082),(145,p 0xd9ab51b55524e610728f1883162882),(290,p 0xd9ab51555120e60e728d14830e1882),(289,p 0xd9ab5154d11ce60e728b10830e1882),(290,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step11792 : Forces 14 118 9 [1,0,0,8,6,7,0,0,0,4,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xd9ab51b65528e610728739069a3082),(1,p 0xd9ab51b5d528e61072873906962882),(3,p 0xd9ab51b5d524e61072873906962882),(1,p 0xd9ab51b55524e61072873906962882),(1,p 0x6cd5a8daaa9073083945922082),(1,p 0x6cd5a8baaa9073083945922082),(3,p 0x6cd5a8aaa89073073944922082),(1,p 0x6cd5a8aaa890730739448e1882),(2,p 0x44739c38a1082),(6,p 0xa1082)] ?_
  decide +kernel

theorem step11793 : Forces 14 118 9 [1,0,0,0,6,7,8,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(475,p 0xd9ab51b5ca41c520c29052279a3082),(118,p 0xd9ab51b5ca41c4a0c21051e6962882),(60,p 0xd9ab51554941c420c21051a58e1882),(297,p 0x366ad455321071648e1882),(89,p 0x3662d455321071238e1882),(296,p 0x3662d455121071238e1882)] ?_
  decide +kernel

theorem step11794 : Forces 14 118 9 [1,0,0,0,6,7,0,8,0,4,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11795 : Forces 14 118 9 [1,0,0,0,6,7,0,0,8,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa49cc20e51e6962882),(217,p 0x6ad64d11ce61238e1882)] ?_
  decide +kernel

theorem step11796 : Forces 14 118 9 [1,0,0,0,6,7,0,0,0,4,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step4961 : Forces 14 118 8 [1,0,0,0,6,7,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11790⟩, step11791⟩, step11792⟩, True.intro⟩, True.intro⟩, step11793⟩, step11794⟩, step11795⟩, True.intro⟩, step11796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11797 : Forces 14 118 9 [1,0,0,0,6,0,7,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41033 : Forces 14 118 11 [1,8,0,0,6,0,7,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step79056 : Forces 14 118 12 [1,8,10,0,6,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step79057 : Forces 14 118 12 [1,8,10,11,6,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step79058 : Forces 14 118 12 [1,8,10,0,6,11,7,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step79059 : Forces 14 118 12 [1,8,10,0,6,0,7,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step79060 : Forces 14 118 12 [1,8,10,0,6,0,7,0,11,4,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step79061 : Forces 14 118 12 [1,8,10,0,6,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41034 : Forces 14 118 11 [1,8,10,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79057⟩, True.intro⟩, step79058⟩, True.intro⟩, step79059⟩, step79060⟩, True.intro⟩, step79061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41035 : Forces 14 118 11 [1,8,0,10,6,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8dae520e448314418834518828c2)] ?_
  decide +kernel

theorem step41036 : Forces 14 118 11 [1,8,0,0,6,10,7,0,0,4,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x6cd5a8db65a0e29061482913c618830c2),(661,p 0x6cd5a8daa520e250610828f34518828c2),(496,p 0x366ad4555210710830b24318818c2),(165,p 0x842018c6)] ?_
  decide +kernel

theorem step79062 : Forces 14 118 12 [1,8,0,0,6,0,7,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step127397 : Forces 14 118 13 [1,8,11,0,6,0,7,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127398 : Forces 14 118 13 [1,8,11,12,6,0,7,10,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step127399 : Forces 14 118 13 [1,8,11,0,6,12,7,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step127400 : Forces 14 118 13 [1,8,11,0,6,0,7,10,12,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad054931478c41852082902),(454,p 0xd9ab50d5a45ad04c831478c41852082902)] ?_
  decide +kernel

theorem step127401 : Forces 14 118 13 [1,8,11,0,6,0,7,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79063 : Forces 14 118 12 [1,8,11,0,6,0,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127398⟩, True.intro⟩, step127399⟩, True.intro⟩, True.intro⟩, step127400⟩, True.intro⟩, step127401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79064 : Forces 14 118 12 [1,8,0,11,6,0,7,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step79065 : Forces 14 118 12 [1,8,0,0,6,11,7,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step79066 : Forces 14 118 12 [1,8,0,0,6,0,7,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79067 : Forces 14 118 12 [1,8,0,0,6,0,7,10,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step41037 : Forces 14 118 11 [1,8,0,0,6,0,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79063⟩, step79064⟩, True.intro⟩, step79065⟩, True.intro⟩, True.intro⟩, step79066⟩, True.intro⟩, step79067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41038 : Forces 14 118 11 [1,8,0,0,6,0,7,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41ca90628f34518828c2),(263,p 0x6cd5a86ad254a41c990628d2c518828c2),(264,p 0x6cd5a86ad254a41c88e628d2c418820c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step41039 : Forces 14 118 11 [1,8,0,0,6,0,7,0,0,4,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21960 : Forces 14 118 10 [1,8,0,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41034⟩, step41035⟩, True.intro⟩, step41036⟩, True.intro⟩, step41037⟩, step41038⟩, True.intro⟩, step41039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11798 : Forces 14 118 9 [1,8,0,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21960
  decide +kernel

theorem step11799 : Forces 14 118 9 [1,0,8,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(625,p 0xd9ab51b54a41c990628f1883162882),(313,p 0xd9ab51954a41c890628d1483122082),(312,p 0xd9ab51554841c88e628b10830e1882),(312,p 0x21080a1082)] ?_
  decide +kernel

theorem step11800 : Forces 14 118 9 [1,0,0,8,6,0,7,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step11801 : Forces 14 118 9 [1,0,0,0,6,8,7,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0xd9ab51b6ca41c520c29052279a3082),(392,p 0xd9ab51b54a41c4a0c21051e6962882),(392,p 0x6cd5a8aa6420e21061648e1882),(98,p 0x366ad455121071238e1882),(393,p 0x38a1082)] ?_
  decide +kernel

theorem step11802 : Forces 14 118 9 [1,0,0,0,6,0,7,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11803 : Forces 14 118 9 [1,0,0,0,6,0,7,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11804 : Forces 14 118 9 [1,0,0,0,6,0,7,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839320c51e6962882),(2,p 0x2aa9283911cc51a4922082),(2,p 0x26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4962 : Forces 14 118 8 [1,0,0,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11798⟩, step11799⟩, step11800⟩, True.intro⟩, step11801⟩, True.intro⟩, step11802⟩, step11803⟩, True.intro⟩, step11804⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
