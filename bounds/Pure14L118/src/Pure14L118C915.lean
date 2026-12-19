import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11571 : Forces 14 118 9 [1,0,7,0,0,0,0,4,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40199 : Forces 14 118 11 [1,8,7,0,0,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40200 : Forces 14 118 11 [1,8,7,10,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(219,p 0x6cd5a8d9a941555320a40c51862883142),(437,p 0x6cd5a8a94941544f18a40a51852882942),(765,p 0x1b356a2a52504d13452902946),(54,p 0x1ab59529282689a2948)] ?_
  decide +kernel

theorem step77009 : Forces 14 118 12 [1,8,7,0,10,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step77010 : Forces 14 118 12 [1,8,7,11,10,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step124944 : Forces 14 118 13 [1,8,7,0,10,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124945 : Forces 14 118 13 [1,8,7,12,10,11,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124946 : Forces 14 118 13 [1,8,7,0,10,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124947 : Forces 14 118 13 [1,8,7,0,10,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124948 : Forces 14 118 13 [1,8,7,0,10,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77011 : Forces 14 118 12 [1,8,7,0,10,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124945⟩, True.intro⟩, True.intro⟩, step124946⟩, True.intro⟩, step124947⟩, True.intro⟩, step124948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77012 : Forces 14 118 12 [1,8,7,0,10,0,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step77013 : Forces 14 118 12 [1,8,7,0,10,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77014 : Forces 14 118 12 [1,8,7,0,10,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40201 : Forces 14 118 11 [1,8,7,0,10,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77010⟩, True.intro⟩, step77011⟩, step77012⟩, True.intro⟩, step77013⟩, True.intro⟩, step77014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77015 : Forces 14 118 12 [1,8,7,0,0,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step77016 : Forces 14 118 12 [1,8,7,11,0,10,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(379,p 0x366ad46cd4a0a94731120a40c51862883142),(151,p 0xd9ab51529282a41cc4462902946),(455,p 0xd9ab51529282641cc3c62902946),(303,p 0x6cd5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124949 : Forces 14 118 13 [1,8,7,0,11,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124950 : Forces 14 118 13 [1,8,7,12,11,10,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124951 : Forces 14 118 13 [1,8,7,0,11,10,12,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124952 : Forces 14 118 13 [1,8,7,0,11,10,0,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124953 : Forces 14 118 13 [1,8,7,0,11,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77017 : Forces 14 118 12 [1,8,7,0,11,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124950⟩, True.intro⟩, True.intro⟩, step124951⟩, True.intro⟩, step124952⟩, True.intro⟩, step124953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77018 : Forces 14 118 12 [1,8,7,0,0,10,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step77019 : Forces 14 118 12 [1,8,7,0,0,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77020 : Forces 14 118 12 [1,8,7,0,0,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40202 : Forces 14 118 11 [1,8,7,0,0,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77016⟩, step77017⟩, True.intro⟩, step77018⟩, True.intro⟩, step77019⟩, True.intro⟩, step77020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40203 : Forces 14 118 11 [1,8,7,0,0,0,10,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step40204 : Forces 14 118 11 [1,8,7,0,0,0,0,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step40205 : Forces 14 118 11 [1,8,7,0,0,0,0,4,0,6,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21572 : Forces 14 118 10 [1,8,7,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40200⟩, step40201⟩, step40202⟩, step40203⟩, True.intro⟩, step40204⟩, True.intro⟩, step40205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11572 : Forces 14 118 9 [1,8,7,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21572
  decide +kernel

theorem step11573 : Forces 14 118 9 [1,0,7,8,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step21573 : Forces 14 118 10 [1,0,7,0,8,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77021 : Forces 14 118 12 [1,9,7,0,8,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step77022 : Forces 14 118 12 [1,9,7,11,8,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step124954 : Forces 14 118 13 [1,9,7,0,8,11,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124955 : Forces 14 118 13 [1,9,7,12,8,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step124956 : Forces 14 118 13 [1,9,7,0,8,11,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124957 : Forces 14 118 13 [1,9,7,0,8,11,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124958 : Forces 14 118 13 [1,9,7,0,8,11,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77023 : Forces 14 118 12 [1,9,7,0,8,11,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124955⟩, True.intro⟩, True.intro⟩, step124956⟩, True.intro⟩, step124957⟩, True.intro⟩, step124958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77024 : Forces 14 118 12 [1,9,7,0,8,0,11,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step77025 : Forces 14 118 12 [1,9,7,0,8,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step77026 : Forces 14 118 12 [1,9,7,0,8,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40206 : Forces 14 118 11 [1,9,7,0,8,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77022⟩, True.intro⟩, step77023⟩, step77024⟩, True.intro⟩, step77025⟩, True.intro⟩, step77026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21574 : Forces 14 118 10 [1,9,7,0,8,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40206
  decide +kernel

theorem step21575 : Forces 14 118 10 [1,0,7,9,8,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21576 : Forces 14 118 10 [1,0,7,0,8,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21577 : Forces 14 118 10 [1,0,7,0,8,0,9,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step21578 : Forces 14 118 10 [1,0,7,0,8,0,0,4,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21579 : Forces 14 118 10 [1,0,7,0,8,0,0,4,0,6,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11574 : Forces 14 118 9 [1,0,7,0,8,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21574⟩, True.intro⟩, step21575⟩, True.intro⟩, step21576⟩, step21577⟩, True.intro⟩, step21578⟩, True.intro⟩, step21579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21580 : Forces 14 118 10 [1,0,7,0,0,8,0,4,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77027 : Forces 14 118 12 [1,9,7,0,0,8,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step77028 : Forces 14 118 12 [1,9,7,11,0,8,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(379,p 0x366ad46cd4a0a94731120a40c51862883142),(151,p 0xd9ab51529282a41cc4462902946),(455,p 0xd9ab51529282641cc3c62902946),(303,p 0x6cd5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124959 : Forces 14 118 13 [1,9,7,0,11,8,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124960 : Forces 14 118 13 [1,9,7,12,11,8,0,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step124961 : Forces 14 118 13 [1,9,7,0,11,8,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124962 : Forces 14 118 13 [1,9,7,0,11,8,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124963 : Forces 14 118 13 [1,9,7,0,11,8,0,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77029 : Forces 14 118 12 [1,9,7,0,11,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124960⟩, True.intro⟩, True.intro⟩, step124961⟩, True.intro⟩, step124962⟩, True.intro⟩, step124963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77030 : Forces 14 118 12 [1,9,7,0,0,8,11,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e25262268a41842082102),(555,p 0x1b356a2a525025272258a41842082102),(556,p 0x1b356a2a525025271e58841842082102),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step77031 : Forces 14 118 12 [1,9,7,0,0,8,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step77032 : Forces 14 118 12 [1,9,7,0,0,8,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40207 : Forces 14 118 11 [1,9,7,0,0,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77028⟩, step77029⟩, True.intro⟩, step77030⟩, True.intro⟩, step77031⟩, True.intro⟩, step77032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21581 : Forces 14 118 10 [1,9,7,0,0,8,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40207
  decide +kernel

theorem step21582 : Forces 14 118 10 [1,0,7,9,0,8,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21583 : Forces 14 118 10 [1,0,7,0,9,8,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21584 : Forces 14 118 10 [1,0,7,0,0,8,9,4,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21585 : Forces 14 118 10 [1,0,7,0,0,8,0,4,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21586 : Forces 14 118 10 [1,0,7,0,0,8,0,4,0,6,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11575 : Forces 14 118 9 [1,0,7,0,0,8,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21581⟩, True.intro⟩, step21582⟩, step21583⟩, True.intro⟩, step21584⟩, True.intro⟩, step21585⟩, True.intro⟩, step21586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11576 : Forces 14 118 9 [1,0,7,0,0,0,8,4,0,6,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11577 : Forces 14 118 9 [1,0,7,0,0,0,0,4,8,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step11578 : Forces 14 118 9 [1,0,7,0,0,0,0,4,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x365a504d344f1483162882),(85,p 0x2e5a504d33cd1483122082),(169,p 0x2e52504d33cd1083122082),(170,p 0x2e4a504d13cd1083122082),(169,p 0x264a5044f34b10830e1882),(424,p 0x99294113cd14840e1882),(85,p 0x992940f34b10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4885 : Forces 14 118 8 [1,0,7,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11572⟩, True.intro⟩, step11573⟩, step11574⟩, step11575⟩, step11576⟩, True.intro⟩, step11577⟩, True.intro⟩, step11578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4886 : Forces 14 118 8 [1,0,0,7,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(99,p 0x1b356a366a505d54c829069a3082),(99,p 0x1b356a366a505d54482906962882),(149,p 0x1b356a366a505554482906962882),(49,p 0x1b356a366a505534472906962882),(792,p 0x1b356a2a52504d13c62905922082),(50,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step11579 : Forces 14 118 9 [1,0,0,0,7,0,0,4,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40208 : Forces 14 118 11 [1,8,0,0,7,0,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step77033 : Forces 14 118 12 [1,8,10,0,7,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step77034 : Forces 14 118 12 [1,8,10,11,7,0,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step77035 : Forces 14 118 12 [1,8,10,0,7,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124964 : Forces 14 118 13 [1,8,10,0,7,0,11,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124965 : Forces 14 118 13 [1,8,10,12,7,0,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step124966 : Forces 14 118 13 [1,8,10,0,7,12,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step124967 : Forces 14 118 13 [1,8,10,0,7,0,11,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step124968 : Forces 14 118 13 [1,8,10,0,7,0,11,4,0,6,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step77036 : Forces 14 118 12 [1,8,10,0,7,0,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124965⟩, True.intro⟩, step124966⟩, True.intro⟩, True.intro⟩, step124967⟩, True.intro⟩, step124968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77037 : Forces 14 118 12 [1,8,10,0,7,0,0,4,11,6,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step77038 : Forces 14 118 12 [1,8,10,0,7,0,0,4,0,6,11,3,2] [] Required := by
  refine priced 9999 [(714,p 0xa94941144631458a41842082102),(1429,p 0x2a4a5044f18c5162106),(1428,p 0x99294113463142108)] ?_
  decide +kernel

theorem step40209 : Forces 14 118 11 [1,8,10,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77034⟩, True.intro⟩, step77035⟩, step77036⟩, True.intro⟩, step77037⟩, True.intro⟩, step77038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40210 : Forces 14 118 11 [1,8,0,10,7,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10000 [(377,p 0x6cd5a8d9a94154c8314418834518828c2),(189,p 0x6cd5a8d9894154c8314418834518828c2),(189,p 0x6cd5a8a94941344831431882c518828c2),(188,p 0x6cd5a8a94941344831431882c418820c2),(189,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step77039 : Forces 14 118 12 [1,8,0,0,7,10,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124969 : Forces 14 118 13 [1,8,11,0,7,10,0,4,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124970 : Forces 14 118 13 [1,8,11,12,7,10,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step124971 : Forces 14 118 13 [1,8,11,0,7,10,12,4,0,6,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x1b356a366a50292714930949488c41852082902),(750,p 0x6cd5a8a94940949c68a41842082102),(250,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step124972 : Forces 14 118 13 [1,8,11,0,7,10,0,4,12,6,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124973 : Forces 14 118 13 [1,8,11,0,7,10,0,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77040 : Forces 14 118 12 [1,8,11,0,7,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step124969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124970⟩, True.intro⟩, True.intro⟩, step124971⟩, True.intro⟩, step124972⟩, True.intro⟩, step124973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77041 : Forces 14 118 12 [1,8,0,11,7,10,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730839441c834618830c2),(313,p 0x366ad46cd4a0a92730839441c834518828c2),(521,p 0x1b356a2a52504c839841ca2c418820c2),(104,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step77042 : Forces 14 118 12 [1,8,0,0,7,10,11,4,0,6,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(445,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step77043 : Forces 14 118 12 [1,8,0,0,7,10,0,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step77044 : Forces 14 118 12 [1,8,0,0,7,10,0,4,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step40211 : Forces 14 118 11 [1,8,0,0,7,10,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77040⟩, step77041⟩, True.intro⟩, True.intro⟩, step77042⟩, True.intro⟩, step77043⟩, True.intro⟩, step77044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40212 : Forces 14 118 11 [1,8,0,0,7,0,10,4,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step40213 : Forces 14 118 11 [1,8,0,0,7,0,0,4,10,6,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40214 : Forces 14 118 11 [1,8,0,0,7,0,0,4,0,6,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21587 : Forces 14 118 10 [1,8,0,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40209⟩, step40210⟩, True.intro⟩, step40211⟩, step40212⟩, True.intro⟩, step40213⟩, True.intro⟩, step40214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11580 : Forces 14 118 9 [1,8,0,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21587
  decide +kernel

theorem step21588 : Forces 14 118 10 [1,0,8,0,7,0,0,4,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77045 : Forces 14 118 12 [1,9,8,0,7,0,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step77046 : Forces 14 118 12 [1,9,8,11,7,0,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step77047 : Forces 14 118 12 [1,9,8,0,7,11,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77048 : Forces 14 118 12 [1,9,8,0,7,0,11,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(51,p 0x366ad46cd4a0524e54931478c41852082902),(180,p 0x366ad46cd4a0524e44831468a41852082902),(1051,p 0x366ad454a4a0524e44831468a41842082102),(154,p 0xd9ab51529281293911cc5162106)] ?_
  decide +kernel

theorem step77049 : Forces 14 118 12 [1,9,8,0,7,0,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step77050 : Forces 14 118 12 [1,9,8,0,7,0,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step40215 : Forces 14 118 11 [1,9,8,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77046⟩, True.intro⟩, step77047⟩, step77048⟩, True.intro⟩, step77049⟩, True.intro⟩, step77050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21589 : Forces 14 118 10 [1,9,8,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40215
  decide +kernel

theorem step21590 : Forces 14 118 10 [1,0,8,9,7,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21591 : Forces 14 118 10 [1,0,8,0,7,9,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21592 : Forces 14 118 10 [1,0,8,0,7,0,9,4,0,6,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21593 : Forces 14 118 10 [1,0,8,0,7,0,0,4,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21594 : Forces 14 118 10 [1,0,8,0,7,0,0,4,0,6,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11581 : Forces 14 118 9 [1,0,8,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21589⟩, True.intro⟩, step21590⟩, True.intro⟩, step21591⟩, step21592⟩, True.intro⟩, step21593⟩, True.intro⟩, step21594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11582 : Forces 14 118 9 [1,0,0,8,7,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step11583 : Forces 14 118 9 [1,0,0,0,7,8,0,4,0,6,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11584 : Forces 14 118 9 [1,0,0,0,7,0,8,4,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11585 : Forces 14 118 9 [1,0,0,0,7,0,0,4,8,6,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step11586 : Forces 14 118 9 [1,0,0,0,7,0,0,4,0,6,8,3,2] [] Required := by
  refine priced 10004 [(197,p 0x366a5055320c5226962882),(618,p 0x365a5055120c51e6962882),(84,p 0x264a504511cc51a38e1882),(505,p 0x264a5044f18c51238e1882),(85,p 0x4a5244f18c51238a1082)] ?_
  decide +kernel

theorem step4887 : Forces 14 118 8 [1,0,0,0,7,0,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11580⟩, step11581⟩, step11582⟩, True.intro⟩, step11583⟩, step11584⟩, True.intro⟩, step11585⟩, True.intro⟩, step11586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11587 : Forces 14 118 9 [1,0,0,0,0,7,0,4,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40216 : Forces 14 118 11 [1,8,0,0,0,7,0,4,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step77051 : Forces 14 118 12 [1,8,10,0,0,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step77052 : Forces 14 118 12 [1,8,10,11,0,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(379,p 0x366ad46cd4a0a94731120a40c51862883142),(151,p 0xd9ab51529282a41cc4462902946),(455,p 0xd9ab51529282641cc3c62902946),(303,p 0x6cd5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step77053 : Forces 14 118 12 [1,8,10,0,11,7,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step77054 : Forces 14 118 12 [1,8,10,0,0,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step77055 : Forces 14 118 12 [1,8,10,0,0,7,0,4,11,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41728e62678c41852082902)] ?_
  decide +kernel

theorem step77056 : Forces 14 118 12 [1,8,10,0,0,7,0,4,0,6,11,3,2] [] Required := by
  refine priced 8 [(1,p 0xa94941120e61a68841842082102),(1,p 0x99294111ce61a2108),(1,p 0x264a501ce71a2108)] ?_
  decide +kernel

theorem step40217 : Forces 14 118 11 [1,8,10,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77052⟩, step77053⟩, True.intro⟩, step77054⟩, True.intro⟩, step77055⟩, True.intro⟩, step77056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40218 : Forces 14 118 11 [1,8,0,10,0,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step40219 : Forces 14 118 11 [1,8,0,0,10,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d9a941528e612729134618830c2),(151,p 0x6cd5a8a94941320e610728d2c418820c2),(51,p 0x6cd5a8a94941120e60e728d2c418820c2),(555,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step40220 : Forces 14 118 11 [1,8,0,0,0,7,10,4,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step40221 : Forces 14 118 11 [1,8,0,0,0,7,0,4,10,6,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40222 : Forces 14 118 11 [1,8,0,0,0,7,0,4,0,6,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21595 : Forces 14 118 10 [1,8,0,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step40216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40217⟩, step40218⟩, step40219⟩, True.intro⟩, step40220⟩, True.intro⟩, step40221⟩, True.intro⟩, step40222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11588 : Forces 14 118 9 [1,8,0,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21595
  decide +kernel

theorem step21596 : Forces 14 118 10 [1,0,8,0,0,7,0,4,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77057 : Forces 14 118 12 [1,9,8,0,0,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step77058 : Forces 14 118 12 [1,9,8,11,0,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(379,p 0x366ad46cd4a0a94731120a40c51862883142),(151,p 0xd9ab51529282a41cc4462902946),(455,p 0xd9ab51529282641cc3c62902946),(303,p 0x6cd5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step77059 : Forces 14 118 12 [1,9,8,0,11,7,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77060 : Forces 14 118 12 [1,9,8,0,0,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step77061 : Forces 14 118 12 [1,9,8,0,0,7,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step77062 : Forces 14 118 12 [1,9,8,0,0,7,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step40223 : Forces 14 118 11 [1,9,8,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step77057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77058⟩, step77059⟩, True.intro⟩, step77060⟩, True.intro⟩, step77061⟩, True.intro⟩, step77062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21597 : Forces 14 118 10 [1,9,8,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40223
  decide +kernel

theorem step21598 : Forces 14 118 10 [1,0,8,9,0,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21599 : Forces 14 118 10 [1,0,8,0,9,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21600 : Forces 14 118 10 [1,0,8,0,0,7,9,4,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21601 : Forces 14 118 10 [1,0,8,0,0,7,0,4,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21602 : Forces 14 118 10 [1,0,8,0,0,7,0,4,0,6,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11589 : Forces 14 118 9 [1,0,8,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21597⟩, True.intro⟩, step21598⟩, step21599⟩, True.intro⟩, step21600⟩, True.intro⟩, step21601⟩, True.intro⟩, step21602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11590 : Forces 14 118 9 [1,0,0,8,0,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11591 : Forces 14 118 9 [1,0,0,0,8,7,0,4,0,6,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11592 : Forces 14 118 9 [1,0,0,0,0,7,8,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11593 : Forces 14 118 9 [1,0,0,0,0,7,0,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11594 : Forces 14 118 9 [1,0,0,0,0,7,0,4,0,6,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5044839869a48e1882)] ?_
  decide +kernel

theorem step4888 : Forces 14 118 8 [1,0,0,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11588⟩, step11589⟩, step11590⟩, step11591⟩, True.intro⟩, step11592⟩, True.intro⟩, step11593⟩, True.intro⟩, step11594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4889 : Forces 14 118 8 [1,0,0,0,0,0,7,4,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4890 : Forces 14 118 8 [1,0,0,0,0,0,0,4,7,6,0,3,2] [] Required := by
  refine priced 10001 [(81,p 0x1b356a1ab48d5a0aaa89e6962882),(725,p 0x1b356a1ab48b5a0aa689e6962882),(81,p 0x1b356a1ab48b5a0aa679a5922082),(323,p 0xd5ac89e69238e1882),(242,p 0xf18c61238a1082)] ?_
  decide +kernel

theorem step4891 : Forces 14 118 8 [1,0,0,0,0,0,0,4,0,6,7,3,2] [] Required := by
  refine priced 10000 [(593,p 0x6cb4a09a689e5962882),(85,p 0x5cb4a09a679a5922082),(169,p 0x5ca4a09a679a4922082),(170,p 0x5c94a09a279a4922082),(169,p 0x4c94a089e69648e1882),(424,p 0x4c94a089e69638e1882),(85,p 0x4c94a079a59238a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step2093 : Forces 14 118 7 [1,0,0,0,0,0,0,4,0,0,6,3,2] [] Required := by
  refine priced 9999 [(395,p 0x1b6cd4a0aa68a26962882),(131,p 0x1b6cd4a09a689e6962882),(527,p 0x1b4c94a08a269648e1882),(394,p 0x174c94a089e69648e1882),(395,p 0x154c94a089a59238a1082),(395,p 0x94a479a59238a1082),(263,p 0x25291a59238a1082)] ?_
  decide +kernel

theorem step2094 : Forces 14 118 7 [1,0,0,0,0,0,0,0,4,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6db35492eaa689e6962882),(2,p 0x6db29492a9a279a4922082),(2,p 0x1b294a2689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11595 : Forces 14 118 9 [1,6,0,0,0,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
