import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27640 : Forces 14 118 11 [1,3,0,0,5,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step51166 : Forces 14 118 12 [1,3,10,0,5,0,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step51167 : Forces 14 118 12 [1,3,10,11,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step89933 : Forces 14 118 13 [1,3,10,0,5,11,0,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step89934 : Forces 14 118 13 [1,3,10,12,5,11,0,9,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174060 : Forces 14 118 16 [1,3,10,0,5,11,12,9,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174061 : Forces 14 118 16 [1,3,10,15,5,11,12,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step184999 : Forces 14 118 18 [1,3,10,0,5,11,12,9,15,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185000 : Forces 14 118 18 [1,3,10,17,5,11,12,9,15,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step185001 : Forces 14 118 18 [1,3,10,0,5,11,12,9,15,7,17,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step180980 : Forces 14 118 17 [1,3,10,0,5,11,12,9,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step184999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174062 : Forces 14 118 16 [1,3,10,0,5,11,12,9,15,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180980
  decide +kernel

theorem step174063 : Forces 14 118 16 [1,3,10,0,5,11,12,9,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step161386 : Forces 14 118 15 [1,3,10,0,5,11,12,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174062⟩, True.intro⟩, step174063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134432 : Forces 14 118 14 [1,3,10,0,5,11,12,9,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161386
  decide +kernel

theorem step89935 : Forces 14 118 13 [1,3,10,0,5,11,12,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134432
  decide +kernel

theorem step174064 : Forces 14 118 16 [1,3,10,0,5,11,0,9,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174065 : Forces 14 118 16 [1,3,10,15,5,11,0,9,12,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step185002 : Forces 14 118 18 [1,3,10,0,5,11,15,9,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185003 : Forces 14 118 18 [1,3,10,17,5,11,15,9,12,7,0,6,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step185004 : Forces 14 118 18 [1,3,10,0,5,11,15,9,12,7,17,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step180981 : Forces 14 118 17 [1,3,10,0,5,11,15,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step185002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174066 : Forces 14 118 16 [1,3,10,0,5,11,15,9,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180981
  decide +kernel

theorem step174067 : Forces 14 118 16 [1,3,10,0,5,11,0,9,12,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161387 : Forces 14 118 15 [1,3,10,0,5,11,0,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174065⟩, True.intro⟩, True.intro⟩, step174066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134433 : Forces 14 118 14 [1,3,10,0,5,11,0,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161387
  decide +kernel

theorem step89936 : Forces 14 118 13 [1,3,10,0,5,11,0,9,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134433
  decide +kernel

theorem step89937 : Forces 14 118 13 [1,3,10,0,5,11,0,9,0,7,12,6,2] [] Required := by
  refine priced 10002 [(455,p 0x64b4a0990730839468a41852082902),(454,p 0x5ca4a0890730839468a41842082102),(1364,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step51168 : Forces 14 118 12 [1,3,10,0,5,11,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89934⟩, True.intro⟩, True.intro⟩, step89935⟩, True.intro⟩, step89936⟩, True.intro⟩, step89937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89938 : Forces 14 118 13 [1,3,10,0,5,0,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89939 : Forces 14 118 13 [1,3,10,12,5,0,11,9,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step174068 : Forces 14 118 16 [1,3,10,0,5,12,11,9,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174069 : Forces 14 118 16 [1,3,10,15,5,12,11,9,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step180982 : Forces 14 118 17 [1,3,10,0,5,12,11,9,15,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180983 : Forces 14 118 17 [1,3,10,16,5,12,11,9,15,7,0,6,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step180984 : Forces 14 118 17 [1,3,10,0,5,12,11,9,15,7,16,6,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step174070 : Forces 14 118 16 [1,3,10,0,5,12,11,9,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step180982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174071 : Forces 14 118 16 [1,3,10,0,5,12,11,9,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step161388 : Forces 14 118 15 [1,3,10,0,5,12,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174070⟩, True.intro⟩, step174071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134434 : Forces 14 118 14 [1,3,10,0,5,12,11,9,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161388
  decide +kernel

theorem step89940 : Forces 14 118 13 [1,3,10,0,5,12,11,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134434
  decide +kernel

theorem step89941 : Forces 14 118 13 [1,3,10,0,5,0,11,9,12,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step89942 : Forces 14 118 13 [1,3,10,0,5,0,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51169 : Forces 14 118 12 [1,3,10,0,5,0,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89939⟩, True.intro⟩, step89940⟩, True.intro⟩, True.intro⟩, step89941⟩, True.intro⟩, step89942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89943 : Forces 14 118 13 [1,3,10,0,5,0,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89944 : Forces 14 118 13 [1,3,10,12,5,0,0,9,11,7,0,6,2] [] Required := by
  refine collision 2 5 7 10 27 ?_
  decide +kernel

theorem step174072 : Forces 14 118 16 [1,3,10,0,5,12,0,9,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174073 : Forces 14 118 16 [1,3,10,15,5,12,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step174074 : Forces 14 118 16 [1,3,10,0,5,12,15,9,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 10 27 ?_
  decide +kernel

theorem step174075 : Forces 14 118 16 [1,3,10,0,5,12,0,9,11,7,15,6,2] [] Required := by
  refine priced 9 [(1,p 0xa90730839468a41852082902)] ?_
  decide +kernel

theorem step161389 : Forces 14 118 15 [1,3,10,0,5,12,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174073⟩, True.intro⟩, True.intro⟩, step174074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134435 : Forces 14 118 14 [1,3,10,0,5,12,0,9,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161389
  decide +kernel

theorem step89945 : Forces 14 118 13 [1,3,10,0,5,12,0,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134435
  decide +kernel

theorem step89946 : Forces 14 118 13 [1,3,10,0,5,0,12,9,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step89947 : Forces 14 118 13 [1,3,10,0,5,0,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51170 : Forces 14 118 12 [1,3,10,0,5,0,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89944⟩, True.intro⟩, step89945⟩, step89946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51171 : Forces 14 118 12 [1,3,10,0,5,0,0,9,0,7,11,6,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step27641 : Forces 14 118 11 [1,3,10,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51167⟩, True.intro⟩, step51168⟩, step51169⟩, True.intro⟩, step51170⟩, True.intro⟩, step51171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27642 : Forces 14 118 11 [1,3,0,10,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step51172 : Forces 14 118 12 [1,3,0,0,5,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51173 : Forces 14 118 12 [1,3,11,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51174 : Forces 14 118 12 [1,3,0,11,5,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89948 : Forces 14 118 13 [1,3,0,0,5,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89949 : Forces 14 118 13 [1,3,12,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step134436 : Forces 14 118 14 [1,3,0,12,5,10,11,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step134437 : Forces 14 118 14 [1,3,13,12,5,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134438 : Forces 14 118 14 [1,3,0,12,5,10,11,9,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step134439 : Forces 14 118 14 [1,3,0,12,5,10,11,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step89950 : Forces 14 118 13 [1,3,0,12,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134438⟩, True.intro⟩, step134439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89951 : Forces 14 118 13 [1,3,0,0,5,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step89952 : Forces 14 118 13 [1,3,0,0,5,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51175 : Forces 14 118 12 [1,3,0,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89949⟩, step89950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89951⟩, True.intro⟩, step89952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89953 : Forces 14 118 13 [1,3,0,0,5,10,0,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step89954 : Forces 14 118 13 [1,3,12,0,5,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89955 : Forces 14 118 13 [1,3,0,12,5,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step89956 : Forces 14 118 13 [1,3,0,0,5,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step89957 : Forces 14 118 13 [1,3,0,0,5,10,0,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51176 : Forces 14 118 12 [1,3,0,0,5,10,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89954⟩, step89955⟩, True.intro⟩, True.intro⟩, step89956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89958 : Forces 14 118 13 [1,3,0,0,5,10,0,9,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89959 : Forces 14 118 13 [1,3,12,0,5,10,0,9,0,7,11,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89960 : Forces 14 118 13 [1,3,0,12,5,10,0,9,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89961 : Forces 14 118 13 [1,3,0,0,5,10,12,9,0,7,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step89962 : Forces 14 118 13 [1,3,0,0,5,10,0,9,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step51177 : Forces 14 118 12 [1,3,0,0,5,10,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step89958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89959⟩, step89960⟩, True.intro⟩, True.intro⟩, step89961⟩, True.intro⟩, step89962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27643 : Forces 14 118 11 [1,3,0,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51173⟩, step51174⟩, True.intro⟩, True.intro⟩, step51175⟩, True.intro⟩, step51176⟩, True.intro⟩, step51177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51178 : Forces 14 118 12 [1,3,0,0,5,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89963 : Forces 14 118 13 [1,3,11,0,5,0,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89964 : Forces 14 118 13 [1,3,11,12,5,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step134440 : Forces 14 118 14 [1,3,11,0,5,12,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134441 : Forces 14 118 14 [1,3,11,13,5,12,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step134442 : Forces 14 118 14 [1,3,11,0,5,12,10,9,13,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step134443 : Forces 14 118 14 [1,3,11,0,5,12,10,9,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step89965 : Forces 14 118 13 [1,3,11,0,5,12,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134442⟩, True.intro⟩, step134443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89966 : Forces 14 118 13 [1,3,11,0,5,0,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89967 : Forces 14 118 13 [1,3,11,0,5,0,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51179 : Forces 14 118 12 [1,3,11,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89964⟩, True.intro⟩, step89965⟩, True.intro⟩, True.intro⟩, step89966⟩, True.intro⟩, step89967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51180 : Forces 14 118 12 [1,3,0,11,5,0,10,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e4c8314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step89968 : Forces 14 118 13 [1,3,0,0,5,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89969 : Forces 14 118 13 [1,3,12,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step134444 : Forces 14 118 14 [1,3,0,12,5,11,10,9,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step134445 : Forces 14 118 14 [1,3,13,12,5,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134446 : Forces 14 118 14 [1,3,0,12,5,11,10,9,13,7,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step134447 : Forces 14 118 14 [1,3,0,12,5,11,10,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step89970 : Forces 14 118 13 [1,3,0,12,5,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134446⟩, True.intro⟩, step134447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89971 : Forces 14 118 13 [1,3,0,0,5,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89972 : Forces 14 118 13 [1,3,0,0,5,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51181 : Forces 14 118 12 [1,3,0,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89969⟩, step89970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89971⟩, True.intro⟩, step89972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89973 : Forces 14 118 13 [1,3,0,0,5,0,10,9,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134448 : Forces 14 118 14 [1,3,12,0,5,0,10,9,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134449 : Forces 14 118 14 [1,3,12,13,5,0,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134450 : Forces 14 118 14 [1,3,12,0,5,13,10,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step134451 : Forces 14 118 14 [1,3,12,0,5,0,10,9,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step89974 : Forces 14 118 13 [1,3,12,0,5,0,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step134448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134449⟩, True.intro⟩, step134450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89975 : Forces 14 118 13 [1,3,0,12,5,0,10,9,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89976 : Forces 14 118 13 [1,3,0,0,5,12,10,9,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step89977 : Forces 14 118 13 [1,3,0,0,5,0,10,9,11,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51182 : Forces 14 118 12 [1,3,0,0,5,0,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89974⟩, step89975⟩, True.intro⟩, step89976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51183 : Forces 14 118 12 [1,3,0,0,5,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27644 : Forces 14 118 11 [1,3,0,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51179⟩, step51180⟩, True.intro⟩, step51181⟩, True.intro⟩, True.intro⟩, step51182⟩, True.intro⟩, step51183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51184 : Forces 14 118 12 [1,3,0,0,5,0,0,9,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step89978 : Forces 14 118 13 [1,3,11,0,5,0,0,9,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step89979 : Forces 14 118 13 [1,3,11,12,5,0,0,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89980 : Forces 14 118 13 [1,3,11,0,5,12,0,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step134452 : Forces 14 118 14 [1,3,11,0,5,0,12,9,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134453 : Forces 14 118 14 [1,3,11,13,5,0,12,9,10,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step180985 : Forces 14 118 17 [1,3,11,0,5,13,12,9,10,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180986 : Forces 14 118 17 [1,3,11,16,5,13,12,9,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step180987 : Forces 14 118 17 [1,3,11,0,5,13,12,9,10,7,16,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174076 : Forces 14 118 16 [1,3,11,0,5,13,12,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step180985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161390 : Forces 14 118 15 [1,3,11,0,5,13,12,9,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174076
  decide +kernel

theorem step134454 : Forces 14 118 14 [1,3,11,0,5,13,12,9,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161390
  decide +kernel

theorem step134455 : Forces 14 118 14 [1,3,11,0,5,0,12,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89981 : Forces 14 118 13 [1,3,11,0,5,0,12,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134453⟩, True.intro⟩, step134454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89982 : Forces 14 118 13 [1,3,11,0,5,0,0,9,10,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51185 : Forces 14 118 12 [1,3,11,0,5,0,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89979⟩, True.intro⟩, step89980⟩, step89981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51186 : Forces 14 118 12 [1,3,0,11,5,0,0,9,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step51187 : Forces 14 118 12 [1,3,0,0,5,11,0,9,10,7,0,6,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step89983 : Forces 14 118 13 [1,3,0,0,5,0,11,9,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134456 : Forces 14 118 14 [1,3,12,0,5,0,11,9,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134457 : Forces 14 118 14 [1,3,12,13,5,0,11,9,10,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step161391 : Forces 14 118 15 [1,3,12,0,5,13,11,9,10,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step161392 : Forces 14 118 15 [1,3,12,14,5,13,11,9,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step161393 : Forces 14 118 15 [1,3,12,0,5,13,11,9,10,7,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step134458 : Forces 14 118 14 [1,3,12,0,5,13,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step161391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134459 : Forces 14 118 14 [1,3,12,0,5,0,11,9,10,7,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step89984 : Forces 14 118 13 [1,3,12,0,5,0,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134457⟩, True.intro⟩, step134458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89985 : Forces 14 118 13 [1,3,0,12,5,0,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89986 : Forces 14 118 13 [1,3,0,0,5,12,11,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step89987 : Forces 14 118 13 [1,3,0,0,5,0,11,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51188 : Forces 14 118 12 [1,3,0,0,5,0,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89984⟩, step89985⟩, True.intro⟩, step89986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51189 : Forces 14 118 12 [1,3,0,0,5,0,0,9,10,7,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27645 : Forces 14 118 11 [1,3,0,0,5,0,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step51184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51185⟩, step51186⟩, True.intro⟩, step51187⟩, step51188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27646 : Forces 14 118 11 [1,3,0,0,5,0,0,9,0,7,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b2d2826890628f2c518828c2),(834,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step14460 : Forces 14 118 10 [1,3,0,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27641⟩, step27642⟩, True.intro⟩, step27643⟩, step27644⟩, True.intro⟩, step27645⟩, True.intro⟩, step27646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27647 : Forces 14 118 11 [1,3,0,0,5,0,0,0,9,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step27648 : Forces 14 118 11 [1,3,10,0,5,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x5ad644f3463142108),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step27649 : Forces 14 118 11 [1,3,0,10,5,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step51190 : Forces 14 118 12 [1,3,0,0,5,10,0,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51191 : Forces 14 118 12 [1,3,11,0,5,10,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51192 : Forces 14 118 12 [1,3,0,11,5,10,0,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step89988 : Forces 14 118 13 [1,3,0,0,5,10,11,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89989 : Forces 14 118 13 [1,3,12,0,5,10,11,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step89990 : Forces 14 118 13 [1,3,0,12,5,10,11,0,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89991 : Forces 14 118 13 [1,3,0,0,5,10,11,12,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step89992 : Forces 14 118 13 [1,3,0,0,5,10,11,0,9,7,12,6,2] [] Required := by
  refine priced 10001 [(556,p 0x2e520e250610828f2c518828c2),(277,p 0x2a4a0e210610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step51193 : Forces 14 118 12 [1,3,0,0,5,10,11,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step89988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89989⟩, step89990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89991⟩, True.intro⟩, True.intro⟩, step89992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51194 : Forces 14 118 12 [1,3,0,0,5,10,0,11,9,7,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51195 : Forces 14 118 12 [1,3,0,0,5,10,0,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step27650 : Forces 14 118 11 [1,3,0,0,5,10,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step51190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51191⟩, step51192⟩, True.intro⟩, True.intro⟩, step51193⟩, step51194⟩, True.intro⟩, True.intro⟩, step51195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51196 : Forces 14 118 12 [1,3,0,0,5,0,10,0,9,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89993 : Forces 14 118 13 [1,3,11,0,5,0,10,0,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89994 : Forces 14 118 13 [1,3,11,12,5,0,10,0,9,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step134460 : Forces 14 118 14 [1,3,11,0,5,12,10,0,9,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134461 : Forces 14 118 14 [1,3,11,13,5,12,10,0,9,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step134462 : Forces 14 118 14 [1,3,11,0,5,12,10,13,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step134463 : Forces 14 118 14 [1,3,11,0,5,12,10,0,9,7,13,6,2] [] Required := by
  refine priced 10001 [(741,p 0x15290712830841468a41852082902),(370,p 0x4c941c58841842082102),(370,p 0x44841c2108),(1112,p 0x84202108)] ?_
  decide +kernel

theorem step89995 : Forces 14 118 13 [1,3,11,0,5,12,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step134460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134462⟩, True.intro⟩, True.intro⟩, step134463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134464 : Forces 14 118 14 [1,3,11,0,5,0,10,12,9,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134465 : Forces 14 118 14 [1,3,11,13,5,0,10,12,9,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step134466 : Forces 14 118 14 [1,3,11,0,5,13,10,12,9,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step134467 : Forces 14 118 14 [1,3,11,0,5,0,10,12,9,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89996 : Forces 14 118 13 [1,3,11,0,5,0,10,12,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step134464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134465⟩, True.intro⟩, step134466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89997 : Forces 14 118 13 [1,3,11,0,5,0,10,0,9,7,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51197 : Forces 14 118 12 [1,3,11,0,5,0,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step89993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89994⟩, True.intro⟩, step89995⟩, True.intro⟩, step89996⟩, True.intro⟩, True.intro⟩, step89997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51198 : Forces 14 118 12 [1,3,0,11,5,0,10,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step51199 : Forces 14 118 12 [1,3,0,0,5,11,10,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step89998 : Forces 14 118 13 [1,3,0,0,5,0,10,11,9,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89999 : Forces 14 118 13 [1,3,12,0,5,0,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step90000 : Forces 14 118 13 [1,3,0,12,5,0,10,11,9,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step90001 : Forces 14 118 13 [1,3,0,0,5,12,10,11,9,7,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step90002 : Forces 14 118 13 [1,3,0,0,5,0,10,11,9,7,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51200 : Forces 14 118 12 [1,3,0,0,5,0,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step89998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89999⟩, step90000⟩, True.intro⟩, step90001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51201 : Forces 14 118 12 [1,3,0,0,5,0,10,0,9,7,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27651 : Forces 14 118 11 [1,3,0,0,5,0,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step51196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51197⟩, step51198⟩, True.intro⟩, step51199⟩, True.intro⟩, step51200⟩, True.intro⟩, True.intro⟩, step51201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27652 : Forces 14 118 11 [1,3,0,0,5,0,0,10,9,7,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a86ad235682aa92628f34618830c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step27653 : Forces 14 118 11 [1,3,0,0,5,0,0,0,9,7,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step14461 : Forces 14 118 10 [1,3,0,0,5,0,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step27647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27648⟩, step27649⟩, True.intro⟩, step27650⟩, step27651⟩, step27652⟩, True.intro⟩, True.intro⟩, step27653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14462 : Forces 14 118 10 [1,3,0,0,5,0,0,0,0,7,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x36baa890628f2c518828c2),(92,p 0x32aa6890628f2c518828c2),(93,p 0x2eaa288e628d2c518828c2),(463,p 0x2a9a278e628d1c318818c2),(648,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step14463 : Forces 14 118 10 [1,3,0,0,5,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step14464 : Forces 14 118 10 [1,3,9,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step14465 : Forces 14 118 10 [1,3,0,9,5,0,0,0,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d955344731439882c518828c2),(1,p 0xaa689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step27654 : Forces 14 118 11 [1,3,0,0,5,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27655 : Forces 14 118 11 [1,3,10,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27656 : Forces 14 118 11 [1,3,0,10,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27657 : Forces 14 118 11 [1,3,0,0,5,9,10,0,0,0,7,6,2] [] Required := by
  refine priced 10004 [(323,p 0x36daa4a0e250610828f34518828c2),(645,p 0xdaa990838d1c318818c2),(1613,p 0xba6990838b1c318818c2),(645,p 0x154c84202908)] ?_
  decide +kernel

theorem step51202 : Forces 14 118 12 [1,3,0,0,5,9,0,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51203 : Forces 14 118 12 [1,3,11,0,5,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step51204 : Forces 14 118 12 [1,3,0,11,5,9,0,10,0,0,7,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step51205 : Forces 14 118 12 [1,3,0,0,5,9,11,10,0,0,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x6d5252812938d1c318818c2),(2666,p 0x2e992940b1c318818c2),(1334,p 0x5494a42908)] ?_
  decide +kernel

theorem step90003 : Forces 14 118 13 [1,3,0,0,5,9,0,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90004 : Forces 14 118 13 [1,3,12,0,5,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90005 : Forces 14 118 13 [1,3,0,12,5,9,0,10,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step90006 : Forces 14 118 13 [1,3,0,0,5,9,12,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step90007 : Forces 14 118 13 [1,3,0,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine priced 4999 [(185,p 0x1324e610728f34618830c2),(741,p 0x111ce60e728d1c318818c2),(185,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step51206 : Forces 14 118 12 [1,3,0,0,5,9,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step90003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90004⟩, step90005⟩, True.intro⟩, True.intro⟩, step90006⟩, True.intro⟩, True.intro⟩, step90007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51207 : Forces 14 118 12 [1,3,0,0,5,9,0,10,0,11,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0xd9a941524e612728f34618830c2),(1250,p 0xa9294111ce60e728d1c318818c2),(416,p 0x25290e738b1c318818c2)] ?_
  decide +kernel

theorem step27658 : Forces 14 118 11 [1,3,0,0,5,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step51202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51203⟩, step51204⟩, True.intro⟩, True.intro⟩, step51205⟩, True.intro⟩, step51206⟩, step51207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51208 : Forces 14 118 12 [1,3,0,0,5,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step51209 : Forces 14 118 12 [1,3,11,0,5,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step51210 : Forces 14 118 12 [1,3,0,11,5,9,0,0,10,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step90008 : Forces 14 118 13 [1,3,0,0,5,9,11,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step90009 : Forces 14 118 13 [1,3,12,0,5,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90010 : Forces 14 118 13 [1,3,0,12,5,9,11,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xa52842101c318818c2),(6667,p 0xa5284210)] ?_
  decide +kernel

theorem step90011 : Forces 14 118 13 [1,3,0,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step90012 : Forces 14 118 13 [1,3,0,0,5,9,11,0,10,12,7,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step51211 : Forces 14 118 12 [1,3,0,0,5,9,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90009⟩, step90010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90011⟩, True.intro⟩, step90012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90013 : Forces 14 118 13 [1,3,0,0,5,9,0,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90014 : Forces 14 118 13 [1,3,12,0,5,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90015 : Forces 14 118 13 [1,3,0,12,5,9,0,11,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step90016 : Forces 14 118 13 [1,3,0,0,5,9,12,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step90017 : Forces 14 118 13 [1,3,0,0,5,9,0,11,10,12,7,6,2] [] Required := by
  refine priced 4999 [(185,p 0x1324e610728f34618830c2),(741,p 0x111ce60e728d1c318818c2),(185,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step51212 : Forces 14 118 12 [1,3,0,0,5,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90014⟩, step90015⟩, True.intro⟩, True.intro⟩, step90016⟩, True.intro⟩, True.intro⟩, step90017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51213 : Forces 14 118 12 [1,3,0,0,5,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step27659 : Forces 14 118 11 [1,3,0,0,5,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step51208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51209⟩, step51210⟩, True.intro⟩, True.intro⟩, step51211⟩, step51212⟩, True.intro⟩, step51213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27660 : Forces 14 118 11 [1,3,0,0,5,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14466 : Forces 14 118 10 [1,3,0,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27655⟩, step27656⟩, True.intro⟩, True.intro⟩, step27657⟩, step27658⟩, step27659⟩, step27660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
