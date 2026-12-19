import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13590 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a278c41852082902),(2,p 0x1b6ca524aa689e68841842082102),(2,p 0x6ca5289a279a2108)] ?_
  decide +kernel

theorem step13591 : Forces 14 118 10 [1,6,8,9,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 13 [(1,p 0xdb66a925d54d11ca40c51852882942),(1,p 0x1b54a5249a27962948)] ?_
  decide +kernel

theorem step26144 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step26145 : Forces 14 118 11 [1,6,8,10,9,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step48323 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step48324 : Forces 14 118 12 [1,6,8,11,9,10,0,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step86500 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86501 : Forces 14 118 13 [1,6,8,12,9,10,11,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step132731 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step132732 : Forces 14 118 14 [1,6,8,13,9,10,11,12,4,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step132733 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,13,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132734 : Forces 14 118 14 [1,6,8,0,9,10,11,12,4,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86502 : Forces 14 118 13 [1,6,8,0,9,10,11,12,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step132731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132733⟩, step132734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86503 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0x18b5894202108)] ?_
  decide +kernel

theorem step86504 : Forces 14 118 13 [1,6,8,0,9,10,11,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48325 : Forces 14 118 12 [1,6,8,0,9,10,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86502⟩, True.intro⟩, step86503⟩, step86504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48326 : Forces 14 118 12 [1,6,8,0,9,10,0,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48327 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48328 : Forces 14 118 12 [1,6,8,0,9,10,0,0,4,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x2e52924cf1ce6162106),(1,p 0x2a52924cf1ce6162106),(1,p 0xa94a4933c73982108),(1,p 0x52944c739c2108)] ?_
  decide +kernel

theorem step26146 : Forces 14 118 11 [1,6,8,0,9,10,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48324⟩, True.intro⟩, True.intro⟩, step48325⟩, step48326⟩, True.intro⟩, step48327⟩, step48328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48329 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48330 : Forces 14 118 12 [1,6,8,11,9,0,10,0,4,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step86505 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86506 : Forces 14 118 13 [1,6,8,12,9,11,10,0,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step132735 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step132736 : Forces 14 118 14 [1,6,8,13,9,11,10,12,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step132737 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,13,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132738 : Forces 14 118 14 [1,6,8,0,9,11,10,12,4,0,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86507 : Forces 14 118 13 [1,6,8,0,9,11,10,12,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step132735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132737⟩, step132738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86508 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830841468a41852082902)] ?_
  decide +kernel

theorem step86509 : Forces 14 118 13 [1,6,8,0,9,11,10,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48331 : Forces 14 118 12 [1,6,8,0,9,11,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86507⟩, True.intro⟩, step86508⟩, step86509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48332 : Forces 14 118 12 [1,6,8,0,9,0,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48333 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48334 : Forces 14 118 12 [1,6,8,0,9,0,10,0,4,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c731468a41852082902),(2,p 0x294a1284063182108)] ?_
  decide +kernel

theorem step26147 : Forces 14 118 11 [1,6,8,0,9,0,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48330⟩, True.intro⟩, step48331⟩, True.intro⟩, step48332⟩, True.intro⟩, step48333⟩, step48334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26148 : Forces 14 118 11 [1,6,8,0,9,0,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step26149 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26150 : Forces 14 118 11 [1,6,8,0,9,0,0,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13592 : Forces 14 118 10 [1,6,8,0,9,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26145⟩, True.intro⟩, step26146⟩, step26147⟩, step26148⟩, True.intro⟩, step26149⟩, step26150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26151 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step26152 : Forces 14 118 11 [1,6,8,10,0,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step48335 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step48336 : Forces 14 118 12 [1,6,8,11,10,9,0,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step86510 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86511 : Forces 14 118 13 [1,6,8,12,10,9,11,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86512 : Forces 14 118 13 [1,6,8,0,10,9,11,12,4,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0xdb66a92314814a38a51878c41862083102),(1177,p 0x6d52949122106)] ?_
  decide +kernel

theorem step86513 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0x18b5894202108)] ?_
  decide +kernel

theorem step86514 : Forces 14 118 13 [1,6,8,0,10,9,11,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48337 : Forces 14 118 12 [1,6,8,0,10,9,11,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86512⟩, True.intro⟩, step86513⟩, step86514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48338 : Forces 14 118 12 [1,6,8,0,10,9,0,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48339 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48340 : Forces 14 118 12 [1,6,8,0,10,9,0,0,4,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x2e52924cf1ce6162106),(1,p 0x2a52924cf1ce6162106),(1,p 0xa94a4933c73982108),(1,p 0x52944c739c2108)] ?_
  decide +kernel

theorem step26153 : Forces 14 118 11 [1,6,8,0,10,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48336⟩, True.intro⟩, True.intro⟩, step48337⟩, step48338⟩, True.intro⟩, step48339⟩, step48340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48341 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step48342 : Forces 14 118 12 [1,6,8,11,0,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step86515 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86516 : Forces 14 118 13 [1,6,8,12,11,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step86517 : Forces 14 118 13 [1,6,8,0,11,9,10,12,4,0,0,2,3] [] Required := by
  refine priced 9999 [(588,p 0xdb66a92314814a38a51878c41862083102),(1177,p 0x6d52949122106)] ?_
  decide +kernel

theorem step132739 : Forces 14 118 14 [1,6,8,0,11,9,10,0,4,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132740 : Forces 14 118 14 [1,6,8,13,11,9,10,0,4,12,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab49b29071483094144208),(385,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step132741 : Forces 14 118 14 [1,6,8,0,11,9,10,13,4,12,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132742 : Forces 14 118 14 [1,6,8,0,11,9,10,0,4,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86518 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step132739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132741⟩, True.intro⟩, True.intro⟩, step132742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86519 : Forces 14 118 13 [1,6,8,0,11,9,10,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48343 : Forces 14 118 12 [1,6,8,0,11,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86517⟩, True.intro⟩, step86518⟩, step86519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48344 : Forces 14 118 12 [1,6,8,0,0,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48345 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48346 : Forces 14 118 12 [1,6,8,0,0,9,10,0,4,0,11,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x15294912840d2c420c2104),(3333,p 0x2a52922508162108)] ?_
  decide +kernel

theorem step26154 : Forces 14 118 11 [1,6,8,0,0,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48342⟩, step48343⟩, True.intro⟩, True.intro⟩, step48344⟩, True.intro⟩, step48345⟩, step48346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26155 : Forces 14 118 11 [1,6,8,0,0,9,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step26156 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26157 : Forces 14 118 11 [1,6,8,0,0,9,0,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13593 : Forces 14 118 10 [1,6,8,0,0,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26152⟩, step26153⟩, True.intro⟩, step26154⟩, step26155⟩, True.intro⟩, step26156⟩, step26157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26158 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step26159 : Forces 14 118 11 [1,6,8,10,0,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step48347 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step48348 : Forces 14 118 12 [1,6,8,11,10,0,9,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step86520 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86521 : Forces 14 118 13 [1,6,8,12,10,11,9,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86522 : Forces 14 118 13 [1,6,8,0,10,11,9,12,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86523 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830841468a41852082902)] ?_
  decide +kernel

theorem step86524 : Forces 14 118 13 [1,6,8,0,10,11,9,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48349 : Forces 14 118 12 [1,6,8,0,10,11,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86522⟩, True.intro⟩, step86523⟩, step86524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48350 : Forces 14 118 12 [1,6,8,0,10,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48351 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48352 : Forces 14 118 12 [1,6,8,0,10,0,9,0,4,0,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c731468a41852082902),(2,p 0x294a1284063182108)] ?_
  decide +kernel

theorem step26160 : Forces 14 118 11 [1,6,8,0,10,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48348⟩, True.intro⟩, step48349⟩, True.intro⟩, step48350⟩, True.intro⟩, step48351⟩, step48352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48353 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step48354 : Forces 14 118 12 [1,6,8,11,0,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step86525 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86526 : Forces 14 118 13 [1,6,8,12,11,10,9,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b9483894184a0a),(189,p 0x1b6cd524b948389418420a),(189,p 0xdb66a9254941c4a0c),(188,p 0xdb6629254941c4a0c),(189,p 0x6d52949264a0e),(189,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step86527 : Forces 14 118 13 [1,6,8,0,11,10,9,12,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step132743 : Forces 14 118 14 [1,6,8,0,11,10,9,0,4,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132744 : Forces 14 118 14 [1,6,8,13,11,10,9,0,4,12,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step132745 : Forces 14 118 14 [1,6,8,0,11,10,9,13,4,12,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48c5a078c41862083102),(1333,p 0xc5ac2108)] ?_
  decide +kernel

theorem step132746 : Forces 14 118 14 [1,6,8,0,11,10,9,0,4,12,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86528 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step132743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132745⟩, True.intro⟩, True.intro⟩, step132746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86529 : Forces 14 118 13 [1,6,8,0,11,10,9,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48355 : Forces 14 118 12 [1,6,8,0,11,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86527⟩, True.intro⟩, step86528⟩, step86529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48356 : Forces 14 118 12 [1,6,8,0,0,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step48357 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48358 : Forces 14 118 12 [1,6,8,0,0,10,9,0,4,0,11,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x15294912840d2c420c2104),(3333,p 0x2a52922508162108)] ?_
  decide +kernel

theorem step26161 : Forces 14 118 11 [1,6,8,0,0,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48354⟩, step48355⟩, True.intro⟩, True.intro⟩, step48356⟩, True.intro⟩, step48357⟩, step48358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26162 : Forces 14 118 11 [1,6,8,0,0,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step26163 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26164 : Forces 14 118 11 [1,6,8,0,0,0,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13594 : Forces 14 118 10 [1,6,8,0,0,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26159⟩, step26160⟩, step26161⟩, True.intro⟩, step26162⟩, True.intro⟩, step26163⟩, step26164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26165 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step26166 : Forces 14 118 11 [1,6,8,10,0,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26167 : Forces 14 118 11 [1,6,8,0,10,0,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(345,p 0x6db35491aa4154c931478c41862083102),(345,p 0x6db354918a4154c931468c41852082902),(689,p 0xdaa52924cf18c5162106)] ?_
  decide +kernel

theorem step26168 : Forces 14 118 11 [1,6,8,0,0,10,0,9,4,0,0,2,3] [] Required := by
  refine priced 10004 [(538,p 0x6db35491aa41528e62678c41862083102),(107,p 0x6d5294914a4131ce61a58841842082102),(108,p 0x36a94a4931ce61a58841842082102),(860,p 0xdaa52924473986922106),(107,p 0x36a94a48739c5922106)] ?_
  decide +kernel

theorem step26169 : Forces 14 118 11 [1,6,8,0,0,0,10,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x6db354914a40a51c99e68a41852082902),(185,p 0x1b54a52479a58841842082102),(1481,p 0x6d529491e6922106),(1111,p 0xa5286962108)] ?_
  decide +kernel

theorem step26170 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26171 : Forces 14 118 11 [1,6,8,0,0,0,0,9,4,0,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13595 : Forces 14 118 10 [1,6,8,0,0,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26166⟩, step26167⟩, step26168⟩, step26169⟩, True.intro⟩, True.intro⟩, step26170⟩, step26171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13596 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,9,0,2,3] [] Required := by
  refine priced 9998 [(690,p 0xd9ab50d5a4baa9a278c41852082902),(344,p 0xd9ab50d5a4aaa99e68a41842082102),(173,p 0x2679a294a)] ?_
  decide +kernel

theorem step13597 : Forces 14 118 10 [1,6,8,0,0,0,0,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6447 : Forces 14 118 9 [1,6,8,0,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13591⟩, step13592⟩, step13593⟩, step13594⟩, step13595⟩, True.intro⟩, step13596⟩, step13597⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
