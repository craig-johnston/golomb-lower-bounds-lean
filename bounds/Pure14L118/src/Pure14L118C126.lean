import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2766 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839320c51e6962882),(2,p 0x36daaa9283911cc51a4922082),(2,p 0x36aa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13439 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25682 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25683 : Forces 14 118 11 [1,7,9,10,6,0,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step25684 : Forces 14 118 11 [1,7,9,0,6,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step47569 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47570 : Forces 14 118 12 [1,7,9,11,6,0,4,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step47571 : Forces 14 118 12 [1,7,9,0,6,11,4,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step85943 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85944 : Forces 14 118 13 [1,7,9,12,6,0,4,10,11,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step85945 : Forces 14 118 13 [1,7,9,0,6,12,4,10,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step132522 : Forces 14 118 14 [1,7,9,0,6,0,4,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132523 : Forces 14 118 14 [1,7,9,13,6,0,4,10,11,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step132524 : Forces 14 118 14 [1,7,9,0,6,13,4,10,11,12,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step132525 : Forces 14 118 14 [1,7,9,0,6,0,4,10,11,12,13,2,3] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step85946 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step132522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132523⟩, True.intro⟩, step132524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85947 : Forces 14 118 13 [1,7,9,0,6,0,4,10,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47572 : Forces 14 118 12 [1,7,9,0,6,0,4,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85944⟩, True.intro⟩, step85945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85946⟩, step85947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85948 : Forces 14 118 13 [1,7,9,0,6,0,4,10,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85949 : Forces 14 118 13 [1,7,9,12,6,0,4,10,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step85950 : Forces 14 118 13 [1,7,9,0,6,12,4,10,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step132526 : Forces 14 118 14 [1,7,9,0,6,0,4,10,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132527 : Forces 14 118 14 [1,7,9,13,6,0,4,10,12,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step132528 : Forces 14 118 14 [1,7,9,0,6,13,4,10,12,11,0,2,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step132529 : Forces 14 118 14 [1,7,9,0,6,0,4,10,12,11,13,2,3] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step85951 : Forces 14 118 13 [1,7,9,0,6,0,4,10,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step132526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132527⟩, True.intro⟩, step132528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85952 : Forces 14 118 13 [1,7,9,0,6,0,4,10,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47573 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85949⟩, True.intro⟩, step85950⟩, True.intro⟩, True.intro⟩, step85951⟩, True.intro⟩, step85952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47574 : Forces 14 118 12 [1,7,9,0,6,0,4,10,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25685 : Forces 14 118 11 [1,7,9,0,6,0,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47570⟩, True.intro⟩, step47571⟩, True.intro⟩, True.intro⟩, step47572⟩, step47573⟩, step47574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47575 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47576 : Forces 14 118 12 [1,7,9,11,6,0,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step47577 : Forces 14 118 12 [1,7,9,0,6,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step85953 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85954 : Forces 14 118 13 [1,7,9,12,6,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step85955 : Forces 14 118 13 [1,7,9,0,6,12,4,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85956 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,12,0,2,3] [] Required := by
  refine priced 10003 [(513,p 0x6cd5a86ad24c931478a41852082902),(513,p 0x6cd5a86ad24c831468a41852082902),(256,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step85957 : Forces 14 118 13 [1,7,9,0,6,0,4,11,10,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47578 : Forces 14 118 12 [1,7,9,0,6,0,4,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85954⟩, True.intro⟩, step85955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85956⟩, step85957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47579 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,11,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step47580 : Forces 14 118 12 [1,7,9,0,6,0,4,0,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25686 : Forces 14 118 11 [1,7,9,0,6,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47576⟩, True.intro⟩, step47577⟩, True.intro⟩, step47578⟩, True.intro⟩, step47579⟩, step47580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47581 : Forces 14 118 12 [1,7,9,0,6,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47582 : Forces 14 118 12 [1,7,9,11,6,0,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step47583 : Forces 14 118 12 [1,7,9,0,6,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step85958 : Forces 14 118 13 [1,7,9,0,6,0,4,11,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85959 : Forces 14 118 13 [1,7,9,12,6,0,4,11,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step85960 : Forces 14 118 13 [1,7,9,0,6,12,4,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85961 : Forces 14 118 13 [1,7,9,0,6,0,4,11,12,10,0,2,3] [] Required := by
  refine priced 5001 [(435,p 0x6cd5a86ad24c831478a41852082902),(217,p 0xd98b5111cc5162106)] ?_
  decide +kernel

theorem step85962 : Forces 14 118 13 [1,7,9,0,6,0,4,11,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47584 : Forces 14 118 12 [1,7,9,0,6,0,4,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85959⟩, True.intro⟩, step85960⟩, True.intro⟩, True.intro⟩, step85961⟩, True.intro⟩, step85962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47585 : Forces 14 118 12 [1,7,9,0,6,0,4,0,11,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e4c831478a41852082902),(333,p 0x366ad435692a520e4c831468a41852082902),(333,p 0x356b26420e3c73142108)] ?_
  decide +kernel

theorem step47586 : Forces 14 118 12 [1,7,9,0,6,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25687 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47582⟩, True.intro⟩, step47583⟩, True.intro⟩, step47584⟩, step47585⟩, True.intro⟩, step47586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25688 : Forces 14 118 11 [1,7,9,0,6,0,4,0,0,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x36aa64a0e44731458a41842082102),(1,p 0xcaa992838f1cc5162106)] ?_
  decide +kernel

theorem step13440 : Forces 14 118 10 [1,7,9,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25683⟩, True.intro⟩, step25684⟩, True.intro⟩, step25685⟩, step25686⟩, step25687⟩, step25688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13441 : Forces 14 118 10 [1,7,0,9,6,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(860,p 0xdb6daa520e4c831439882c518828c2),(108,p 0xdb6aa64a0e44831439882c418820c2),(107,p 0xdb6aa64a0e44731431882c418820c2),(215,p 0x6d54d321071e318a1c318818c2),(108,p 0x36aa6890838631818c6)] ?_
  decide +kernel

theorem step13442 : Forces 14 118 10 [1,7,0,0,6,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(217,p 0xdb6db2520e29061282913c618830c2),(435,p 0xdb6daa520e250612828f34518828c2),(218,p 0x6db553210710830d24318818c2),(217,p 0x6d9553210710830d1c318818c2),(435,p 0x36aaa89083891c318818c2)] ?_
  decide +kernel

theorem step25689 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47587 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47588 : Forces 14 118 12 [1,7,10,11,6,0,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step47589 : Forces 14 118 12 [1,7,10,0,6,11,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step85963 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85964 : Forces 14 118 13 [1,7,10,12,6,0,4,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step85965 : Forces 14 118 13 [1,7,10,0,6,12,4,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step85966 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,12,0,2,3] [] Required := by
  refine priced 5001 [(435,p 0x6cd5a86ad24c831478a41852082902),(217,p 0xd98b5111cc5162106)] ?_
  decide +kernel

theorem step85967 : Forces 14 118 13 [1,7,10,0,6,0,4,9,11,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47590 : Forces 14 118 12 [1,7,10,0,6,0,4,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85964⟩, True.intro⟩, step85965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85966⟩, step85967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85968 : Forces 14 118 13 [1,7,10,0,6,0,4,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85969 : Forces 14 118 13 [1,7,10,12,6,0,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step85970 : Forces 14 118 13 [1,7,10,0,6,12,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step85971 : Forces 14 118 13 [1,7,10,0,6,0,4,9,12,11,0,2,3] [] Required := by
  refine priced 5001 [(435,p 0x6cd5a86ad24c831478a41852082902),(217,p 0xd98b5111cc5162106)] ?_
  decide +kernel

theorem step85972 : Forces 14 118 13 [1,7,10,0,6,0,4,9,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47591 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85969⟩, True.intro⟩, step85970⟩, True.intro⟩, True.intro⟩, step85971⟩, True.intro⟩, step85972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47592 : Forces 14 118 12 [1,7,10,0,6,0,4,9,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25690 : Forces 14 118 11 [1,7,10,0,6,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47588⟩, True.intro⟩, step47589⟩, True.intro⟩, True.intro⟩, step47590⟩, step47591⟩, step47592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25691 : Forces 14 118 11 [1,7,0,10,6,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step25692 : Forces 14 118 11 [1,7,0,0,6,10,4,9,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step25693 : Forces 14 118 11 [1,7,0,0,6,0,4,9,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step25694 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,10,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x6cd5a8d94940a49c990628f2c518828c2),(435,p 0x6cd5a8c94940a49c990628f2c518828c2),(434,p 0x6cd5a8a92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step25695 : Forces 14 118 11 [1,7,0,0,6,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step13443 : Forces 14 118 10 [1,7,0,0,6,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25690⟩, step25691⟩, True.intro⟩, step25692⟩, True.intro⟩, True.intro⟩, step25693⟩, step25694⟩, step25695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13444 : Forces 14 118 10 [1,7,0,0,6,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0xdb66a9254a41c990628f2c518828c2),(385,p 0xdb252924c941c78e628b24318818c2),(384,p 0xdaa52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step13445 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0xd9ab51b54a41c990628f2c518828c2),(435,p 0xd9ab51954a41c990628f2c518828c2),(434,p 0xd9ab5154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step25696 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25697 : Forces 14 118 11 [1,7,10,0,6,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x36aa64a0e44731458a41842082102),(1,p 0xcaa992838f1cc5162106)] ?_
  decide +kernel

theorem step25698 : Forces 14 118 11 [1,7,0,10,6,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36daa520e4c831439882c518828c2),(527,p 0x36caa4a0e44831439882c518828c2),(526,p 0xaa6890838731818c6),(526,p 0x264210)] ?_
  decide +kernel

theorem step25699 : Forces 14 118 11 [1,7,0,0,6,10,4,0,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25700 : Forces 14 118 11 [1,7,0,0,6,0,4,10,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25701 : Forces 14 118 11 [1,7,0,0,6,0,4,0,10,0,9,2,3] [] Required := by
  refine priced 25 [(2,p 0x366a9254a41c990628f2c518828c2),(1,p 0x3252924c941c78e628b24318818c2),(1,p 0x52944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25702 : Forces 14 118 11 [1,7,0,0,6,0,4,0,0,10,9,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13446 : Forces 14 118 10 [1,7,0,0,6,0,4,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25697⟩, step25698⟩, True.intro⟩, step25699⟩, True.intro⟩, step25700⟩, step25701⟩, step25702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6370 : Forces 14 118 9 [1,7,0,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13440⟩, step13441⟩, True.intro⟩, step13442⟩, True.intro⟩, step13443⟩, step13444⟩, step13445⟩, step13446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2767 : Forces 14 118 8 [1,7,0,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6370
  decide +kernel

theorem step6371 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25703 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step25704 : Forces 14 118 11 [1,8,7,10,6,0,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step25705 : Forces 14 118 11 [1,8,7,0,6,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step47593 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47594 : Forces 14 118 12 [1,8,7,11,6,0,4,10,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step47595 : Forces 14 118 12 [1,8,7,0,6,11,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step85973 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85974 : Forces 14 118 13 [1,8,7,12,6,0,4,10,11,0,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step85975 : Forces 14 118 13 [1,8,7,0,6,12,4,10,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step85976 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,12,0,2,3] [] Required := by
  refine priced 5001 [(435,p 0x6cd5a86ad24c831478a41852082902),(217,p 0xd98b5111cc5162106)] ?_
  decide +kernel

theorem step85977 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,0,12,2,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step47596 : Forces 14 118 12 [1,8,7,0,6,0,4,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85974⟩, True.intro⟩, step85975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85976⟩, step85977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47597 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47598 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25706 : Forces 14 118 11 [1,8,7,0,6,0,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47594⟩, True.intro⟩, step47595⟩, True.intro⟩, True.intro⟩, step47596⟩, step47597⟩, step47598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25707 : Forces 14 118 11 [1,8,7,0,6,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x6db35492a520e4c831478a41852082902),(385,p 0x1b64a524992838f1cc5162106),(384,p 0x1b54a524992838f1cc5162106)] ?_
  decide +kernel

theorem step25708 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,10,0,2,3] [] Required := by
  refine priced 10002 [(189,p 0x6cd5a8daa520e4c831478c41852082902),(566,p 0x6cd5a8daa520e4c831478a41852082902),(188,p 0x6cd5a8aaa4a0e44831458a41842082102),(189,p 0x1b356a2a99283911cc5162106),(189,p 0x1b316a2a99283911cc5162106)] ?_
  decide +kernel

theorem step25709 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13447 : Forces 14 118 10 [1,8,7,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25704⟩, True.intro⟩, step25705⟩, True.intro⟩, step25706⟩, step25707⟩, step25708⟩, step25709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6372 : Forces 14 118 9 [1,8,7,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13447
  decide +kernel

theorem step6373 : Forces 14 118 9 [1,0,7,8,6,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6374 : Forces 14 118 9 [1,0,7,0,6,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(161,p 0xdb6db2520e29061482911c831e3882),(162,p 0xdb6dae520e290612828f1c831a3082),(129,p 0xdb6dae520e250610828f1883162882),(161,p 0xdb6daa520e250610828f1883162882),(387,p 0x6d9553210710830b10830e1882),(65,p 0xdaaaa6420e10840e1882),(516,p 0xdaaaa2420e10840e1882),(64,p 0xdaa9a2420e10840e1882)] ?_
  decide +kernel

theorem step6375 : Forces 14 118 9 [1,0,7,0,6,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xdb6d94940a49c990628d1483162882),(833,p 0xdb6a94940949c890628b1483122082),(208,p 0xdaaa92940949c88e628b10830e1882),(209,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6376 : Forces 14 118 9 [1,0,7,0,6,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(472,p 0xdb66a9254a41c990628f1883162882),(283,p 0xdb66a9254a41c990628d1483162882),(188,p 0xdb252924c941c88e628b10830e1882),(283,p 0xdb252924c941c78e628b10830e1882),(189,p 0xdaa52924c941c78e628b10830e1882),(94,p 0x36a94a49325070e630b10830e1882)] ?_
  decide +kernel

theorem step6377 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c990628f1883162882),(666,p 0xd9ab51554941c88e628b14830e1882)] ?_
  decide +kernel

theorem step6378 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(57,p 0x6db5ca41c990628f1c83162882),(57,p 0x6db54a41c890628f1883162882),(170,p 0x6db54a41c890628d1483162882),(57,p 0x6d94c941c890628d1483162882),(625,p 0x6d54c941c78e628b14830e1882),(568,p 0x6534c941c78e628b14830e1882),(625,p 0x6534c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step2768 : Forces 14 118 8 [1,0,7,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6372⟩, True.intro⟩, step6373⟩, True.intro⟩, step6374⟩, True.intro⟩, step6375⟩, step6376⟩, step6377⟩, step6378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2769 : Forces 14 118 8 [1,0,0,7,6,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db6ca41c992628831079a3082),(233,p 0x1b6db5ca41c99062883106962882),(407,p 0x1b6db5ca41c99062873106962882),(73,p 0x1b6db54941c89062873106962882),(160,p 0x1b6d754941c89062873105962882),(73,p 0x1b6d754941c88e62873105962882),(102,p 0x36aa6990838631848a1082),(58,p 0xd5ac9a2420e18c60a1082),(102,p 0x356b26421018c60a1082)] ?_
  decide +kernel

theorem step2770 : Forces 14 118 8 [1,0,0,0,6,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(31,p 0x1b6db54a41c520c25052279a3082),(719,p 0x1b6db54a41c4a0c25051e6962882),(313,p 0x1b6d54c841c420c21051a48e1882),(124,p 0x6d755321071238e1882),(126,p 0x6d755121071238e1882),(124,p 0x6d54d121071238e1882),(32,p 0x5494a438a1082)] ?_
  decide +kernel

theorem step6379 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25710 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step85978 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step85979 : Forces 14 118 13 [1,8,10,12,6,0,4,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step85980 : Forces 14 118 13 [1,8,10,0,6,12,4,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step85981 : Forces 14 118 13 [1,8,10,0,6,0,4,7,12,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85982 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,12,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step85983 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,0,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44831458a41842082102),(1428,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step47599 : Forces 14 118 12 [1,8,10,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step85978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85979⟩, True.intro⟩, step85980⟩, True.intro⟩, True.intro⟩, step85981⟩, step85982⟩, step85983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25711 : Forces 14 118 11 [1,8,10,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step47599
  decide +kernel

theorem step25712 : Forces 14 118 11 [1,8,0,10,6,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step25713 : Forces 14 118 11 [1,8,0,0,6,10,4,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step25714 : Forces 14 118 11 [1,8,0,0,6,0,4,7,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step25715 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,10,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x6cd5a8d94940a49c990628f2c518828c2),(435,p 0x6cd5a8c94940a49c990628f2c518828c2),(434,p 0x6cd5a8a92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step25716 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step13448 : Forces 14 118 10 [1,8,0,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25711⟩, step25712⟩, True.intro⟩, step25713⟩, True.intro⟩, True.intro⟩, step25714⟩, step25715⟩, step25716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6380 : Forces 14 118 9 [1,8,0,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13448
  decide +kernel

theorem step6381 : Forces 14 118 9 [1,0,8,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xdb6d94940a49c990628d1483162882),(833,p 0xdb6a94940949c890628b1483122082),(208,p 0xdaaa92940949c88e628b10830e1882),(209,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6382 : Forces 14 118 9 [1,0,0,8,6,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(58,p 0xdb6d98940a49c99262893107962882),(761,p 0xdb6d96940a49c99062873106962882),(175,p 0xdb6a92940949c89062873105962882),(59,p 0x36aa64a503c631438e1882)] ?_
  decide +kernel

theorem step6383 : Forces 14 118 9 [1,0,0,0,6,8,4,7,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6384 : Forces 14 118 9 [1,0,0,0,6,0,4,7,8,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a39320c51e6962882),(217,p 0xd94a50f18c51238e1882)] ?_
  decide +kernel

theorem step6385 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,8,0,2,3] [] Required := by
  refine priced 10001 [(208,p 0xd9ab51b35281a939528c52279a3082),(296,p 0xd9ab51b2d2814939120c51a5962882),(564,p 0xd9ab515292812939120c51a5922082),(89,p 0x6cd5a8a9294111cc51648e1882),(327,p 0x38a1082)] ?_
  decide +kernel

theorem step6386 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,0,8,2,3] [] Required := by
  refine priced 9998 [(412,p 0x6db352818939324c5227962882),(928,p 0x6d325281293911cc51658e1882),(103,p 0x1525291638a1082),(516,p 0x25291238a1082),(206,p 0x1238a1082),(670,p 0xa1082)] ?_
  decide +kernel

theorem step2771 : Forces 14 118 8 [1,0,0,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6380⟩, step6381⟩, step6382⟩, True.intro⟩, step6383⟩, True.intro⟩, True.intro⟩, step6384⟩, step6385⟩, step6386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2772 : Forces 14 118 8 [1,0,0,0,6,0,4,0,7,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x1b6cd524a94839320c51e5962882),(385,p 0x1b64a524992838f1cc51648e1882),(384,p 0x1b54a524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step2773 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1b356a36a94839320c51e6962882),(702,p 0x1b356a36a94839320c51e5962882),(176,p 0x1b356a2a992839120c51648e1882),(175,p 0x1b356a2a99083911cc51648e1882),(351,p 0x842038a1082),(175,p 0x38a1082)] ?_
  decide +kernel

theorem step2774 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(238,p 0xdb6a94839320c51e5962882),(238,p 0xdb6a94839320c51e5922082),(476,p 0xdae99283911cc51a5922082),(477,p 0xdaa992838f1cc51648e1882),(476,p 0x9a2420e18c61238a1082),(476,p 0x26421018c61238a1082)] ?_
  decide +kernel

theorem step1414 : Forces 14 118 7 [1,0,0,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step2766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2767⟩, step2768⟩, step2769⟩, True.intro⟩, step2770⟩, True.intro⟩, step2771⟩, step2772⟩, step2773⟩, step2774⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
