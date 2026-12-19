import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9886 : Forces 14 118 9 [1,0,5,0,7,0,0,3,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35876 : Forces 14 118 11 [1,8,5,0,7,0,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35877 : Forces 14 118 11 [1,8,5,10,7,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step68082 : Forces 14 118 12 [1,8,5,0,7,10,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68083 : Forces 14 118 12 [1,8,5,11,7,10,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68084 : Forces 14 118 12 [1,8,5,0,7,10,11,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step68085 : Forces 14 118 12 [1,8,5,0,7,10,0,3,11,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step114548 : Forces 14 118 13 [1,8,5,0,7,10,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114549 : Forces 14 118 13 [1,8,5,12,7,10,0,3,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step114550 : Forces 14 118 13 [1,8,5,0,7,10,12,3,0,11,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114551 : Forces 14 118 13 [1,8,5,0,7,10,0,3,12,11,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114552 : Forces 14 118 13 [1,8,5,0,7,10,0,3,0,11,12,4,2] [] Required := by
  refine priced 9998 [(204,p 0x6cd4a0a92730839478c41862083102),(612,p 0x5ca4a0990730839468a41852082902),(1837,p 0x992940839c2108)] ?_
  decide +kernel

theorem step68086 : Forces 14 118 12 [1,8,5,0,7,10,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114549⟩, True.intro⟩, True.intro⟩, step114550⟩, True.intro⟩, step114551⟩, True.intro⟩, step114552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68087 : Forces 14 118 12 [1,8,5,0,7,10,0,3,0,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step35878 : Forces 14 118 11 [1,8,5,0,7,10,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68083⟩, True.intro⟩, True.intro⟩, step68084⟩, True.intro⟩, step68085⟩, step68086⟩, step68087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35879 : Forces 14 118 11 [1,8,5,0,7,0,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35880 : Forces 14 118 11 [1,8,5,0,7,0,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step68088 : Forces 14 118 12 [1,8,5,0,7,0,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68089 : Forces 14 118 12 [1,8,5,11,7,0,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step114553 : Forces 14 118 13 [1,8,5,0,7,11,0,3,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114554 : Forces 14 118 13 [1,8,5,12,7,11,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114555 : Forces 14 118 13 [1,8,5,0,7,11,12,3,0,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114556 : Forces 14 118 13 [1,8,5,0,7,11,0,3,12,10,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114557 : Forces 14 118 13 [1,8,5,0,7,11,0,3,0,10,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68090 : Forces 14 118 12 [1,8,5,0,7,11,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step114553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114554⟩, True.intro⟩, True.intro⟩, step114555⟩, True.intro⟩, step114556⟩, True.intro⟩, step114557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68091 : Forces 14 118 12 [1,8,5,0,7,0,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step68092 : Forces 14 118 12 [1,8,5,0,7,0,0,3,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68093 : Forces 14 118 12 [1,8,5,0,7,0,0,3,0,10,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941144631458841842082102),(1666,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35881 : Forces 14 118 11 [1,8,5,0,7,0,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68089⟩, True.intro⟩, step68090⟩, step68091⟩, True.intro⟩, step68092⟩, True.intro⟩, step68093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35882 : Forces 14 118 11 [1,8,5,0,7,0,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18991 : Forces 14 118 10 [1,8,5,0,7,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35877⟩, True.intro⟩, step35878⟩, step35879⟩, True.intro⟩, step35880⟩, step35881⟩, step35882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9887 : Forces 14 118 9 [1,8,5,0,7,0,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18991
  decide +kernel

theorem step9888 : Forces 14 118 9 [1,0,5,8,7,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18992 : Forces 14 118 10 [1,0,5,0,7,8,0,3,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18993 : Forces 14 118 10 [1,9,5,0,7,8,0,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step18994 : Forces 14 118 10 [1,0,5,9,7,8,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18995 : Forces 14 118 10 [1,0,5,0,7,8,9,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(182,p 0x6db6cd4a0524e292614929118831a3082),(30,p 0x6db6cd4a0524e292612929118831a3082),(91,p 0x6db6cd4a04a4e252612929118831a3082),(30,p 0x36db66a50252712930d18831a3082),(182,p 0x36dae5a50252712930d1883122082),(606,p 0x1b6d5292812938d1083122082),(303,p 0x36aa64a5010840e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step18996 : Forces 14 118 10 [1,0,5,0,7,8,0,3,9,0,0,4,2] [] Required := by
  refine priced 9999 [(621,p 0x6db35491aa41524e612728d18831a3082),(170,p 0x6db294914a41524e612728d1883162882),(113,p 0x6d5294914a41324e610728b14830e1882),(395,p 0x1b294a2239cc10840e1882)] ?_
  decide +kernel

theorem step18997 : Forces 14 118 10 [1,0,5,0,7,8,0,3,0,9,0,4,2] [] Required := by
  refine priced 10003 [(385,p 0x6cd5a8d9a941528e61272911c831a3082),(64,p 0x6cd5a8d9a941524e610728d1883162882),(320,p 0x6cd5a8a94941320e610728d1483122082),(449,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step18998 : Forces 14 118 10 [1,0,5,0,7,8,0,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step9889 : Forces 14 118 9 [1,0,5,0,7,8,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18993⟩, True.intro⟩, step18994⟩, True.intro⟩, True.intro⟩, step18995⟩, True.intro⟩, step18996⟩, step18997⟩, step18998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9890 : Forces 14 118 9 [1,0,5,0,7,0,8,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(69,p 0xdb6d9a940b49c99262911c83162882),(93,p 0xdb6a94940a49c990628d1483122082),(532,p 0xdb6a94940a49c990628b1483122082),(718,p 0xdb6a94940949c88e628b1483122082),(301,p 0xdaa992940949c78c628b10830e1882),(46,p 0x1b55325281e318a10840e1882)] ?_
  decide +kernel

theorem step9891 : Forces 14 118 9 [1,0,5,0,7,0,0,3,8,0,0,4,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a9235482a992628f18831a3082),(345,p 0xdb66a9231482a992628d1883162882),(689,p 0x6d529492678c628b10830e1882)] ?_
  decide +kernel

theorem step9892 : Forces 14 118 9 [1,0,5,0,7,0,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(87,p 0xd9ab51b35282aa9262911c831a3082),(435,p 0xd9ab51b31282a990628d1883162882),(174,p 0xd9ab515292826890628d1483122082),(521,p 0xd9ab515292826890628b1483122082),(348,p 0x18c60a1082)] ?_
  decide +kernel

theorem step9893 : Forces 14 118 9 [1,0,5,0,7,0,0,3,0,0,8,4,2] [] Required := by
  refine priced 10001 [(299,p 0x6db35282a992628f1883162882),(180,p 0x6db35282a990628d1883162882),(30,p 0x6d72d2826890628d1883162882),(30,p 0x6d5292826890628b1483122082),(120,p 0x6d5292822890628b14830e1882),(1317,p 0x5d325282278c628b10830e1882)] ?_
  decide +kernel

theorem step4187 : Forces 14 118 8 [1,0,5,0,7,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9887⟩, True.intro⟩, step9888⟩, True.intro⟩, step9889⟩, step9890⟩, True.intro⟩, step9891⟩, step9892⟩, step9893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9894 : Forces 14 118 9 [1,0,5,0,0,7,0,3,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35883 : Forces 14 118 11 [1,8,5,0,0,7,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35884 : Forces 14 118 11 [1,8,5,10,0,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(122,p 0x6db54a4a0992731118a40c51852882942),(244,p 0x1b6d529282641cc3c62902946),(488,p 0x1b6d529282641cc3462902946),(487,p 0x1b5d529282641cc3462902946),(244,p 0xdaea94941320e61a3148),(488,p 0xdaea9494111ce61a2948)] ?_
  decide +kernel

theorem step68094 : Forces 14 118 12 [1,8,5,0,10,7,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68095 : Forces 14 118 12 [1,8,5,11,10,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68096 : Forces 14 118 12 [1,8,5,0,10,7,11,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step68097 : Forces 14 118 12 [1,8,5,0,10,7,0,3,11,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step114558 : Forces 14 118 13 [1,8,5,0,10,7,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114559 : Forces 14 118 13 [1,8,5,12,10,7,0,3,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step114560 : Forces 14 118 13 [1,8,5,0,10,7,12,3,0,11,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114561 : Forces 14 118 13 [1,8,5,0,10,7,0,3,12,11,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114562 : Forces 14 118 13 [1,8,5,0,10,7,0,3,0,11,12,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step68098 : Forces 14 118 12 [1,8,5,0,10,7,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114559⟩, True.intro⟩, True.intro⟩, step114560⟩, True.intro⟩, step114561⟩, True.intro⟩, step114562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68099 : Forces 14 118 12 [1,8,5,0,10,7,0,3,0,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step35885 : Forces 14 118 11 [1,8,5,0,10,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68095⟩, True.intro⟩, True.intro⟩, step68096⟩, True.intro⟩, step68097⟩, step68098⟩, step68099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35886 : Forces 14 118 11 [1,8,5,0,0,7,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35887 : Forces 14 118 11 [1,8,5,0,0,7,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step68100 : Forces 14 118 12 [1,8,5,0,0,7,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68101 : Forces 14 118 12 [1,8,5,11,0,7,0,3,0,10,0,4,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step114563 : Forces 14 118 13 [1,8,5,0,11,7,0,3,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114564 : Forces 14 118 13 [1,8,5,12,11,7,0,3,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114565 : Forces 14 118 13 [1,8,5,0,11,7,12,3,0,10,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41842082102),(1,p 0x6cd5a8a94940949c68841842082102)] ?_
  decide +kernel

theorem step114566 : Forces 14 118 13 [1,8,5,0,11,7,0,3,12,10,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114567 : Forces 14 118 13 [1,8,5,0,11,7,0,3,0,10,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68102 : Forces 14 118 12 [1,8,5,0,11,7,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step114563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114564⟩, True.intro⟩, True.intro⟩, step114565⟩, True.intro⟩, step114566⟩, True.intro⟩, step114567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68103 : Forces 14 118 12 [1,8,5,0,0,7,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step68104 : Forces 14 118 12 [1,8,5,0,0,7,0,3,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68105 : Forces 14 118 12 [1,8,5,0,0,7,0,3,0,10,11,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(833,p 0x2a52504483986922106),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35888 : Forces 14 118 11 [1,8,5,0,0,7,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68101⟩, step68102⟩, True.intro⟩, step68103⟩, True.intro⟩, step68104⟩, True.intro⟩, step68105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35889 : Forces 14 118 11 [1,8,5,0,0,7,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18999 : Forces 14 118 10 [1,8,5,0,0,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35884⟩, step35885⟩, True.intro⟩, step35886⟩, True.intro⟩, step35887⟩, step35888⟩, step35889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9895 : Forces 14 118 9 [1,8,5,0,0,7,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18999
  decide +kernel

theorem step9896 : Forces 14 118 9 [1,0,5,8,0,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 9997 [(135,p 0xdb6d9a941528e62641481ca31a3082),(135,p 0xdb6d9a941324e622314818a31a3082),(135,p 0xdb6a94941324e61e314818a3122082),(271,p 0xdb6a94941324e61e314814a3122082),(135,p 0xdb6a94941320e61e314814a3122082),(135,p 0x6db54a4a0990730f18a4122082),(135,p 0x6db54a4a0990730d18a4122082),(270,p 0x6d754a4a0990730d18a4122082),(135,p 0x6d754a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step19000 : Forces 14 118 10 [1,0,5,0,8,7,0,3,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19001 : Forces 14 118 10 [1,9,5,0,8,7,0,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step19002 : Forces 14 118 10 [1,0,5,9,8,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19003 : Forces 14 118 10 [1,0,5,0,8,7,9,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(182,p 0x6db6cd4a0524e292614929118831a3082),(30,p 0x6db6cd4a0524e292612929118831a3082),(91,p 0x6db6cd4a04a4e252612929118831a3082),(30,p 0x36db66a50252712930d18831a3082),(182,p 0x36dae5a50252712930d1883122082),(606,p 0x1b6d5292812938d1083122082),(303,p 0x36aa64a5010840e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step19004 : Forces 14 118 10 [1,0,5,0,8,7,0,3,9,0,0,4,2] [] Required := by
  refine priced 9999 [(621,p 0x6db35491aa41524e612728d18831a3082),(170,p 0x6db294914a41524e612728d1883162882),(113,p 0x6d5294914a41324e610728b14830e1882),(395,p 0x1b294a2239cc10840e1882)] ?_
  decide +kernel

theorem step19005 : Forces 14 118 10 [1,0,5,0,8,7,0,3,0,9,0,4,2] [] Required := by
  refine priced 10003 [(385,p 0x6cd5a8d9a941528e61272911c831a3082),(64,p 0x6cd5a8d9a941524e610728d1883162882),(320,p 0x6cd5a8a94941320e610728d1483122082),(449,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step19006 : Forces 14 118 10 [1,0,5,0,8,7,0,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step9897 : Forces 14 118 9 [1,0,5,0,8,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step19000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19001⟩, True.intro⟩, step19002⟩, True.intro⟩, True.intro⟩, step19003⟩, True.intro⟩, step19004⟩, step19005⟩, step19006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9898 : Forces 14 118 9 [1,0,5,0,0,7,8,3,0,0,0,4,2] [] Required := by
  refine priced 10003 [(197,p 0xdb6d9a940d49c5a4c5532483224082),(57,p 0xdb6b94940a49c4a4c3cd1083122082),(782,p 0x6db54a4a04a4e3cd1083122082),(58,p 0x6db54a4a04a4e34910830e1882),(24,p 0x6d54c94a04a4e34910830e1882),(446,p 0xdaa992940d10840e1882),(24,p 0x2a992940b10840e1882)] ?_
  decide +kernel

theorem step9899 : Forces 14 118 9 [1,0,5,0,0,7,0,3,8,0,0,4,2] [] Required := by
  refine priced 9996 [(30,p 0xdb66a9235482a51cc4d120831a3082),(515,p 0xdb66a9235482a51cc4cf18831a3082),(273,p 0xdae529229482641cc34b1083122082),(182,p 0xdae529229482641cc34910830e1882),(545,p 0x6ca52841ce34910830e1882)] ?_
  decide +kernel

theorem step19007 : Forces 14 118 10 [1,0,5,0,0,7,0,3,0,8,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step68106 : Forces 14 118 12 [1,9,5,0,0,7,0,3,0,8,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68107 : Forces 14 118 12 [1,9,5,11,0,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step114568 : Forces 14 118 13 [1,9,5,0,11,7,0,3,0,8,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114569 : Forces 14 118 13 [1,9,5,12,11,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114570 : Forces 14 118 13 [1,9,5,0,11,7,12,3,0,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114571 : Forces 14 118 13 [1,9,5,0,11,7,0,3,12,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114572 : Forces 14 118 13 [1,9,5,0,11,7,0,3,0,8,12,4,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68108 : Forces 14 118 12 [1,9,5,0,11,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step114568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114569⟩, True.intro⟩, True.intro⟩, step114570⟩, True.intro⟩, step114571⟩, True.intro⟩, step114572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68109 : Forces 14 118 12 [1,9,5,0,0,7,11,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step68110 : Forces 14 118 12 [1,9,5,0,0,7,0,3,11,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68111 : Forces 14 118 12 [1,9,5,0,0,7,0,3,0,8,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step35890 : Forces 14 118 11 [1,9,5,0,0,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step68106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68107⟩, step68108⟩, True.intro⟩, step68109⟩, True.intro⟩, step68110⟩, True.intro⟩, step68111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19008 : Forces 14 118 10 [1,9,5,0,0,7,0,3,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step35890
  decide +kernel

theorem step19009 : Forces 14 118 10 [1,0,5,9,0,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622394818a3162882),(1,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step19010 : Forces 14 118 10 [1,0,5,0,9,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 10003 [(385,p 0x6cd5a8d9a941528e61272911c831a3082),(64,p 0x6cd5a8d9a941524e610728d1883162882),(320,p 0x6cd5a8a94941320e610728d1483122082),(449,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step19011 : Forces 14 118 10 [1,0,5,0,0,7,9,3,0,8,0,4,2] [] Required := by
  refine priced 50 [(4,p 0x6cd5a8a94940a49c4a4c44d1483122082),(1,p 0x366ad454a4a04a4e44d1083122082),(2,p 0x366ad454a4a04a4e3cd1083122082),(1,p 0x3662d454a4a04a4e3cb10830e1882),(1,p 0xd5ac992940d10840e1882)] ?_
  decide +kernel

theorem step19012 : Forces 14 118 10 [1,0,5,0,0,7,0,3,9,8,0,4,2] [] Required := by
  refine priced 10004 [(62,p 0x6cd5a86ad235683659cc55120831a3082),(154,p 0x6cd5a86ad235682a51cc44f1883162882),(525,p 0x6cd5a86ad22d682a49cc44f1883162882),(154,p 0x6cd5a86ad22d682a49cc44d1883122082),(62,p 0x1b356a2a49cc34b1083122082)] ?_
  decide +kernel

theorem step19013 : Forces 14 118 10 [1,0,5,0,0,7,0,3,0,8,9,4,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step9900 : Forces 14 118 9 [1,0,5,0,0,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step19007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19008⟩, True.intro⟩, step19009⟩, step19010⟩, True.intro⟩, step19011⟩, True.intro⟩, step19012⟩, True.intro⟩, step19013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9901 : Forces 14 118 9 [1,0,5,0,0,7,0,3,0,0,8,4,2] [] Required := by
  refine priced 10002 [(38,p 0x6db35282e51cc4d11c831a3082),(363,p 0x6db35282649cc44d18831a3082),(38,p 0x6d92d282649cc44d18831a3082),(305,p 0x6d92d282649cc44d1883122082),(38,p 0x6d529282641cc44d1883122082),(20,p 0x5d325282241cc34d1883122082),(858,p 0x5d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4188 : Forces 14 118 8 [1,0,5,0,0,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step9894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9895⟩, True.intro⟩, step9896⟩, step9897⟩, True.intro⟩, step9898⟩, True.intro⟩, step9899⟩, step9900⟩, step9901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4189 : Forces 14 118 8 [1,0,5,0,0,0,7,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(159,p 0x1b6db35281893934d11c83162882),(224,p 0x1b6d5292814939344d1483162882),(637,p 0x1b6d5292814939144b1483122082),(179,p 0x1b6d5292812939134b1483122082),(147,p 0x1b553252812939134910830e1882),(217,p 0xdaa992941134910830e1882),(146,p 0xdaa992940d2c910830e1882)] ?_
  decide +kernel

theorem step4190 : Forces 14 118 8 [1,0,5,0,0,0,0,3,7,0,0,4,2] [] Required := by
  refine priced 10002 [(481,p 0x1b6cd5246a905554d118831a3082),(87,p 0x1b6cd5246a9055344d1883162882),(272,p 0x1b54a52452904cf34b10830e1882),(12,p 0x1b54a52452904cf34910830e1882),(271,p 0xdaa52924cd34910830e1882),(235,p 0xdaa529244d2c910830e1882),(272,p 0x36529444d2c910830e1882),(24,p 0xd14a50a1082),(74,p 0x18c60a1082),(25,p 0xa1082)] ?_
  decide +kernel

theorem step4191 : Forces 14 118 8 [1,0,5,0,0,0,0,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(238,p 0x1b356a366a505554cf18831a3082),(119,p 0x1b356a366a5055544d1883162882),(238,p 0x1b356a2a52504d144b1483122082),(715,p 0x1b356a2a52504d13cb1483122082),(476,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step4192 : Forces 14 118 8 [1,0,5,0,0,0,0,3,0,0,7,4,2] [] Required := by
  refine priced 10004 [(556,p 0xdb66a5055344d1883162882),(277,p 0xda64a5045134b14830e1882),(186,p 0xca64a5045134b10830e1882),(185,p 0xba64a5045134b10830e1882),(370,p 0xaa64a5045134b10830e1882),(185,p 0xaa64a5044f34b10830e1882),(185,p 0xaa64a5044d34b10830e1882)] ?_
  decide +kernel

end Pure14L118
