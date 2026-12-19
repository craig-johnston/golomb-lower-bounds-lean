import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4581 : Forces 14 118 8 [1,0,4,0,0,0,0,0,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f1883162882),(2,p 0x36d94a4954d13cd1083122082),(2,p 0x3652944d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4582 : Forces 14 118 8 [1,7,4,0,0,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b6cd524aaa99e68c41852082902),(666,p 0x6d529492689e6962106),(667,p 0x6d529492689e6922106),(667,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step4583 : Forces 14 118 8 [1,0,4,7,0,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x1b6cd524baa9a2394818a3162882),(66,p 0x1b6cd524aa699e394818a3162882),(131,p 0x1b6cd524aa699e314814a3122082),(66,p 0x1b6cc524aa699e314814a3122082),(263,p 0x1b54a5249a679a314814a3122082),(264,p 0x36a94a4934cf14a5122082),(65,p 0x36a94a4933cd14a5122082)] ?_
  decide +kernel

theorem step10703 : Forces 14 118 9 [1,0,4,0,7,0,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37360 : Forces 14 118 11 [1,8,4,0,7,0,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step37361 : Forces 14 118 11 [1,8,4,10,7,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step37362 : Forces 14 118 11 [1,8,4,0,7,10,0,0,6,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x6db35492ea92730939478c41862083102),(1579,p 0xdaa52924cf1ce6122106),(1053,p 0x294a2239ce)] ?_
  decide +kernel

theorem step70324 : Forces 14 118 12 [1,8,4,0,7,0,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70325 : Forces 14 118 12 [1,8,4,11,7,0,10,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step169326 : Forces 14 118 15 [1,8,4,0,7,11,10,0,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step169327 : Forces 14 118 15 [1,8,4,14,7,11,10,0,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step178396 : Forces 14 118 16 [1,8,4,0,7,11,10,14,6,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178397 : Forces 14 118 16 [1,8,4,15,7,11,10,14,6,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step178398 : Forces 14 118 16 [1,8,4,0,7,11,10,14,6,15,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178399 : Forces 14 118 16 [1,8,4,0,7,11,10,14,6,0,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169328 : Forces 14 118 15 [1,8,4,0,7,11,10,14,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step178396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178398⟩, step178399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178400 : Forces 14 118 16 [1,8,4,0,7,11,10,0,6,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step178401 : Forces 14 118 16 [1,8,4,15,7,11,10,0,6,14,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step178402 : Forces 14 118 16 [1,8,4,0,7,11,10,15,6,14,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178403 : Forces 14 118 16 [1,8,4,0,7,11,10,0,6,14,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169329 : Forces 14 118 15 [1,8,4,0,7,11,10,0,6,14,0,3,2] [] Required := by
  refine splitGap ?_ step178400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178402⟩, True.intro⟩, True.intro⟩, step178403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169330 : Forces 14 118 15 [1,8,4,0,7,11,10,0,6,0,14,3,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa495250712830841468c41852082902),(769,p 0xa94a4932107122106),(770,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step151980 : Forces 14 118 14 [1,8,4,0,7,11,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step169326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169328⟩, True.intro⟩, step169329⟩, step169330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116762 : Forces 14 118 13 [1,8,4,0,7,11,10,0,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151980
  decide +kernel

theorem step70326 : Forces 14 118 12 [1,8,4,0,7,11,10,0,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116762
  decide +kernel

theorem step169331 : Forces 14 118 15 [1,8,4,0,7,0,10,11,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169332 : Forces 14 118 15 [1,8,4,14,7,0,10,11,6,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step169333 : Forces 14 118 15 [1,8,4,0,7,14,10,11,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step178404 : Forces 14 118 16 [1,8,4,0,7,0,10,11,6,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178405 : Forces 14 118 16 [1,8,4,15,7,0,10,11,6,14,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step183713 : Forces 14 118 17 [1,8,4,0,7,15,10,11,6,14,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183714 : Forces 14 118 17 [1,8,4,16,7,15,10,11,6,14,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183715 : Forces 14 118 17 [1,8,4,0,7,15,10,11,6,14,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178406 : Forces 14 118 16 [1,8,4,0,7,15,10,11,6,14,0,3,2] [] Required := by
  refine splitGap ?_ step183713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178407 : Forces 14 118 16 [1,8,4,0,7,0,10,11,6,14,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169334 : Forces 14 118 15 [1,8,4,0,7,0,10,11,6,14,0,3,2] [] Required := by
  refine splitGap ?_ step178404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178405⟩, True.intro⟩, step178406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169335 : Forces 14 118 15 [1,8,4,0,7,0,10,11,6,0,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151981 : Forces 14 118 14 [1,8,4,0,7,0,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step169331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169332⟩, True.intro⟩, step169333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169334⟩, step169335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116763 : Forces 14 118 13 [1,8,4,0,7,0,10,11,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151981
  decide +kernel

theorem step70327 : Forces 14 118 12 [1,8,4,0,7,0,10,11,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116763
  decide +kernel

theorem step70328 : Forces 14 118 12 [1,8,4,0,7,0,10,0,6,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c731468a41852082902),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step70329 : Forces 14 118 12 [1,8,4,0,7,0,10,0,6,0,11,3,2] [] Required := by
  refine priced 9998 [(333,p 0x1b35492a4a0e44731458a41852082902),(667,p 0x172949264a0e3c731458a41852082902),(333,p 0x172949264a0e3c731458a41842082102),(4000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step37363 : Forces 14 118 11 [1,8,4,0,7,0,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step70324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70325⟩, True.intro⟩, step70326⟩, True.intro⟩, step70327⟩, True.intro⟩, step70328⟩, step70329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70330 : Forces 14 118 12 [1,8,4,0,7,0,0,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step70331 : Forces 14 118 12 [1,8,4,11,7,0,0,10,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step169336 : Forces 14 118 15 [1,8,4,0,7,11,0,10,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step169337 : Forces 14 118 15 [1,8,4,14,7,11,0,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step178408 : Forces 14 118 16 [1,8,4,0,7,11,14,10,6,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178409 : Forces 14 118 16 [1,8,4,15,7,11,14,10,6,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step185825 : Forces 14 118 18 [1,8,4,0,7,11,14,10,6,15,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185826 : Forces 14 118 18 [1,8,4,17,7,11,14,10,6,15,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step185827 : Forces 14 118 18 [1,8,4,0,7,11,14,10,6,15,17,3,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step183716 : Forces 14 118 17 [1,8,4,0,7,11,14,10,6,15,0,3,2] [] Required := by
  refine splitGap ?_ step185825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178410 : Forces 14 118 16 [1,8,4,0,7,11,14,10,6,15,0,3,2] [] Required := by
  refine advance 7 9 ?_ step183716
  decide +kernel

theorem step178411 : Forces 14 118 16 [1,8,4,0,7,11,14,10,6,0,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step169338 : Forces 14 118 15 [1,8,4,0,7,11,14,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step178408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178410⟩, step178411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169339 : Forces 14 118 15 [1,8,4,0,7,11,0,10,6,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a92730939478c41862083102),(370,p 0x1ab58739c2108)] ?_
  decide +kernel

theorem step169340 : Forces 14 118 15 [1,8,4,0,7,11,0,10,6,0,14,3,2] [] Required := by
  refine priced 5 [(1,p 0x14a5111ce6122106),(1,p 0x52941ce7122106),(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step151982 : Forces 14 118 14 [1,8,4,0,7,11,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step169336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169337⟩, True.intro⟩, True.intro⟩, step169338⟩, True.intro⟩, True.intro⟩, step169339⟩, step169340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116764 : Forces 14 118 13 [1,8,4,0,7,11,0,10,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151982
  decide +kernel

theorem step70332 : Forces 14 118 12 [1,8,4,0,7,11,0,10,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116764
  decide +kernel

theorem step169341 : Forces 14 118 15 [1,8,4,0,7,0,11,10,6,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169342 : Forces 14 118 15 [1,8,4,14,7,0,11,10,6,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step169343 : Forces 14 118 15 [1,8,4,0,7,14,11,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step169344 : Forces 14 118 15 [1,8,4,0,7,0,11,10,6,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902)] ?_
  decide +kernel

theorem step169345 : Forces 14 118 15 [1,8,4,0,7,0,11,10,6,0,14,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94a48d18c5162106),(1,p 0x2a52923463142108)] ?_
  decide +kernel

theorem step151983 : Forces 14 118 14 [1,8,4,0,7,0,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step169341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169342⟩, True.intro⟩, step169343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169344⟩, step169345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116765 : Forces 14 118 13 [1,8,4,0,7,0,11,10,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151983
  decide +kernel

theorem step70333 : Forces 14 118 12 [1,8,4,0,7,0,11,10,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116765
  decide +kernel

theorem step70334 : Forces 14 118 12 [1,8,4,0,7,0,0,10,6,11,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70335 : Forces 14 118 12 [1,8,4,0,7,0,0,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37364 : Forces 14 118 11 [1,8,4,0,7,0,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step70330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70331⟩, True.intro⟩, step70332⟩, step70333⟩, True.intro⟩, True.intro⟩, step70334⟩, step70335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37365 : Forces 14 118 11 [1,8,4,0,7,0,0,0,6,10,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6cd5a86ad25d544831468c41852082902),(536,p 0x6cd5a86ad255344731468c41852082902),(178,p 0x6cd5a86ad25533c731458a41842082102),(2679,p 0x89e318c)] ?_
  decide +kernel

theorem step37366 : Forces 14 118 11 [1,8,4,0,7,0,0,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20162 : Forces 14 118 10 [1,8,4,0,7,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37361⟩, True.intro⟩, step37362⟩, step37363⟩, step37364⟩, True.intro⟩, step37365⟩, step37366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10704 : Forces 14 118 9 [1,8,4,0,7,0,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20162
  decide +kernel

theorem step10705 : Forces 14 118 9 [1,0,4,8,7,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10706 : Forces 14 118 9 [1,0,4,0,7,8,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step20163 : Forces 14 118 10 [1,0,4,0,7,0,8,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70336 : Forces 14 118 12 [1,9,4,0,7,0,8,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70337 : Forces 14 118 12 [1,9,4,11,7,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step116766 : Forces 14 118 13 [1,9,4,0,7,11,8,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step116767 : Forces 14 118 13 [1,9,4,12,7,11,8,0,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step116768 : Forces 14 118 13 [1,9,4,0,7,11,8,12,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step116769 : Forces 14 118 13 [1,9,4,0,7,11,8,0,6,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step116770 : Forces 14 118 13 [1,9,4,0,7,11,8,0,6,0,12,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830841478c41852082902),(333,p 0xa94a4894202908),(1667,p 0xa94a4894202108),(333,p 0x94202108)] ?_
  decide +kernel

theorem step70338 : Forces 14 118 12 [1,9,4,0,7,11,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step116766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116768⟩, True.intro⟩, step116769⟩, step116770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70339 : Forces 14 118 12 [1,9,4,0,7,0,8,11,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9aa48a520528e4c931468c41852082902),(416,p 0x36d9aa48a520528e4c831468a41852082902),(417,p 0x36a94a48f18c5162106),(417,p 0x36a94a48f18c5122106)] ?_
  decide +kernel

theorem step70340 : Forces 14 118 12 [1,9,4,0,7,0,8,0,6,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831468c41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step70341 : Forces 14 118 12 [1,9,4,0,7,0,8,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37367 : Forces 14 118 11 [1,9,4,0,7,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step70336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70337⟩, True.intro⟩, step70338⟩, True.intro⟩, step70339⟩, True.intro⟩, step70340⟩, step70341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20164 : Forces 14 118 10 [1,9,4,0,7,0,8,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37367
  decide +kernel

theorem step20165 : Forces 14 118 10 [1,0,4,9,7,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20166 : Forces 14 118 10 [1,0,4,0,7,9,8,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step20167 : Forces 14 118 10 [1,0,4,0,7,0,8,9,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20168 : Forces 14 118 10 [1,0,4,0,7,0,8,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step37368 : Forces 14 118 11 [1,0,4,0,7,0,8,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f1883162882),(2,p 0x36529254941c88e628d1083122082),(2,p 0x14a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37369 : Forces 14 118 11 [1,10,4,0,7,0,8,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37370 : Forces 14 118 11 [1,0,4,10,7,0,8,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37371 : Forces 14 118 11 [1,0,4,0,7,10,8,0,6,0,9,3,2] [] Required := by
  refine priced 9998 [(128,p 0x1b35492a4a0e250610828f1c83162882),(641,p 0x1b35492a4a0e250610828d1883122082),(513,p 0x5ca524990838b10830e1882),(256,p 0x54a524990838b10830e1882),(513,p 0x54a524990838910830e1882)] ?_
  decide +kernel

theorem step37372 : Forces 14 118 11 [1,0,4,0,7,0,8,10,6,0,9,3,2] [] Required := by
  refine priced 10000 [(750,p 0x1b354918a40a51c992628f1883162882),(63,p 0xa52878c628b10830e1882),(312,p 0xa52878c628910830e1882),(312,p 0x294a0c630910830e1882),(313,p 0xa528318c10840e1882)] ?_
  decide +kernel

theorem step37373 : Forces 14 118 11 [1,0,4,0,7,0,8,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f1883162882),(2,p 0x54941c88e628d1083122082),(2,p 0x1321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20169 : Forces 14 118 10 [1,0,4,0,7,0,8,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step37368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37369⟩, True.intro⟩, step37370⟩, True.intro⟩, step37371⟩, True.intro⟩, step37372⟩, True.intro⟩, step37373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10707 : Forces 14 118 9 [1,0,4,0,7,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20164⟩, True.intro⟩, step20165⟩, True.intro⟩, step20166⟩, True.intro⟩, step20167⟩, True.intro⟩, step20168⟩, step20169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10708 : Forces 14 118 9 [1,0,4,0,7,0,0,8,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d482a992628d1883162882),(1,p 0x6d529492278c628b10830e1882)] ?_
  decide +kernel

theorem step10709 : Forces 14 118 9 [1,0,4,0,7,0,0,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10710 : Forces 14 118 9 [1,0,4,0,7,0,0,0,6,0,8,3,2] [] Required := by
  refine priced 10001 [(162,p 0x6cd524daa990628d1883162882),(520,p 0x6cd524aa6990628d1883162882),(519,p 0x6ca5249a678e628b14830e1882),(520,p 0xa5289a278c628910830e1882),(65,p 0x294a2689e318a10840e1882),(32,p 0x52944cf18c60e1882)] ?_
  decide +kernel

theorem step4584 : Forces 14 118 8 [1,0,4,0,7,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10704⟩, True.intro⟩, step10705⟩, True.intro⟩, step10706⟩, step10707⟩, step10708⟩, True.intro⟩, step10709⟩, step10710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10711 : Forces 14 118 9 [1,0,4,0,0,7,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10712 : Forces 14 118 9 [1,8,4,0,0,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x36a94a4933c73986922106),(1,p 0x2ea94a4933c73986922106)] ?_
  decide +kernel

theorem step10713 : Forces 14 118 9 [1,0,4,8,0,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xdb66a925d324e61e394818a3162882),(625,p 0xdb66a9255324e61e394818a3162882),(157,p 0xdb66a9255324e61a314814a3122082),(468,p 0x6d529492a992730d14a4122082)] ?_
  decide +kernel

theorem step10714 : Forces 14 118 9 [1,0,4,0,8,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step10715 : Forces 14 118 9 [1,0,4,0,0,7,8,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(580,p 0xdb66a9254a41c4a0c44f1883162882),(217,p 0xdb66a9254a41c4a0c44d1883122082),(942,p 0x6d5294926420e34910830e1882),(145,p 0x294a0a1082)] ?_
  decide +kernel

theorem step10716 : Forces 14 118 9 [1,0,4,0,0,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0xdb66a9235482a51cc4cf1c831a3082),(36,p 0xdb66a9235482a51cc44f18831a3082),(72,p 0xdb66a9235482a51cc44d18831a3082),(36,p 0xdb66a9235482a49cc44d18831a3082),(72,p 0xdb65a9229482649cc34d1483122082),(107,p 0xdb2529229482641cc34d1483122082),(972,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step10717 : Forces 14 118 9 [1,0,4,0,0,7,0,0,6,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step10718 : Forces 14 118 9 [1,0,4,0,0,7,0,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4585 : Forces 14 118 8 [1,0,4,0,0,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10712⟩, True.intro⟩, step10713⟩, step10714⟩, True.intro⟩, step10715⟩, step10716⟩, True.intro⟩, step10717⟩, step10718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10719 : Forces 14 118 9 [1,0,4,0,0,0,7,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37374 : Forces 14 118 11 [1,8,4,0,0,0,7,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step37375 : Forces 14 118 11 [1,8,4,10,0,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step70342 : Forces 14 118 12 [1,8,4,0,10,0,7,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70343 : Forces 14 118 12 [1,8,4,11,10,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70344 : Forces 14 118 12 [1,8,4,0,10,11,7,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106),(667,p 0x5294)] ?_
  decide +kernel

theorem step70345 : Forces 14 118 12 [1,8,4,0,10,0,7,11,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9aa48a520528e4c931468c41852082902),(416,p 0x36d9aa48a520528e4c831468a41852082902),(417,p 0x36a94a48f18c5162106),(417,p 0x36a94a48f18c5122106)] ?_
  decide +kernel

theorem step70346 : Forces 14 118 12 [1,8,4,0,10,0,7,0,6,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c731468a41852082902),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step70347 : Forces 14 118 12 [1,8,4,0,10,0,7,0,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step37376 : Forces 14 118 11 [1,8,4,0,10,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step70342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70343⟩, True.intro⟩, step70344⟩, True.intro⟩, step70345⟩, True.intro⟩, step70346⟩, step70347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37377 : Forces 14 118 11 [1,8,4,0,0,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(444,p 0x6db35492a520e25062278c41852082902),(223,p 0x6db35492a520e25061e68c41852082902),(1333,p 0xdaa52924c841c6922106),(222,p 0x2a52922108162108),(222,p 0xa528294a)] ?_
  decide +kernel

theorem step37378 : Forces 14 118 11 [1,8,4,0,0,0,7,10,6,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x65529491e5922106)] ?_
  decide +kernel

theorem step37379 : Forces 14 118 11 [1,8,4,0,0,0,7,0,6,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad254a41c9a268c41852082902),(278,p 0x6cd5a86ad254a41c99e58a41842082102),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step37380 : Forces 14 118 11 [1,8,4,0,0,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20170 : Forces 14 118 10 [1,8,4,0,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37375⟩, step37376⟩, step37377⟩, True.intro⟩, step37378⟩, True.intro⟩, step37379⟩, step37380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10720 : Forces 14 118 9 [1,8,4,0,0,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20170
  decide +kernel

theorem step10721 : Forces 14 118 9 [1,0,4,8,0,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step20171 : Forces 14 118 10 [1,0,4,0,8,0,7,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70348 : Forces 14 118 12 [1,9,4,0,8,0,7,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70349 : Forces 14 118 12 [1,9,4,11,8,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step116771 : Forces 14 118 13 [1,9,4,0,8,11,7,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step116772 : Forces 14 118 13 [1,9,4,12,8,11,7,0,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step116773 : Forces 14 118 13 [1,9,4,0,8,11,7,12,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step116774 : Forces 14 118 13 [1,9,4,0,8,11,7,0,6,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116775 : Forces 14 118 13 [1,9,4,0,8,11,7,0,6,0,12,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830841478c41852082902),(333,p 0xa94a4894202908),(1667,p 0xa94a4894202108),(333,p 0x94202108)] ?_
  decide +kernel

theorem step70350 : Forces 14 118 12 [1,9,4,0,8,11,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step116771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116773⟩, True.intro⟩, step116774⟩, step116775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70351 : Forces 14 118 12 [1,9,4,0,8,0,7,11,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9aa48a520528e4c931468c41852082902),(416,p 0x36d9aa48a520528e4c831468a41852082902),(417,p 0x36a94a48f18c5162106),(417,p 0x36a94a48f18c5122106)] ?_
  decide +kernel

theorem step70352 : Forces 14 118 12 [1,9,4,0,8,0,7,0,6,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831468c41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step70353 : Forces 14 118 12 [1,9,4,0,8,0,7,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37381 : Forces 14 118 11 [1,9,4,0,8,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step70348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70349⟩, True.intro⟩, step70350⟩, True.intro⟩, step70351⟩, True.intro⟩, step70352⟩, step70353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20172 : Forces 14 118 10 [1,9,4,0,8,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37381
  decide +kernel

theorem step20173 : Forces 14 118 10 [1,0,4,9,8,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20174 : Forces 14 118 10 [1,0,4,0,8,9,7,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20175 : Forces 14 118 10 [1,0,4,0,8,0,7,9,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20176 : Forces 14 118 10 [1,0,4,0,8,0,7,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step37382 : Forces 14 118 11 [1,0,4,0,8,0,7,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f1883162882),(2,p 0x36529254941c88e628d1083122082),(2,p 0x14a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37383 : Forces 14 118 11 [1,10,4,0,8,0,7,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37384 : Forces 14 118 11 [1,0,4,10,8,0,7,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37385 : Forces 14 118 11 [1,0,4,0,8,10,7,0,6,0,9,3,2] [] Required := by
  refine priced 9998 [(128,p 0x1b35492a4a0e250610828f1c83162882),(641,p 0x1b35492a4a0e250610828d1883122082),(513,p 0x5ca524990838b10830e1882),(256,p 0x54a524990838b10830e1882),(513,p 0x54a524990838910830e1882)] ?_
  decide +kernel

theorem step37386 : Forces 14 118 11 [1,0,4,0,8,0,7,10,6,0,9,3,2] [] Required := by
  refine priced 10000 [(750,p 0x1b354918a40a51c992628f1883162882),(63,p 0xa52878c628b10830e1882),(312,p 0xa52878c628910830e1882),(312,p 0x294a0c630910830e1882),(313,p 0xa528318c10840e1882)] ?_
  decide +kernel

theorem step37387 : Forces 14 118 11 [1,0,4,0,8,0,7,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f1883162882),(2,p 0x54941c88e628d1083122082),(2,p 0x1321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20177 : Forces 14 118 10 [1,0,4,0,8,0,7,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step37382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37383⟩, True.intro⟩, step37384⟩, True.intro⟩, step37385⟩, True.intro⟩, step37386⟩, True.intro⟩, step37387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10722 : Forces 14 118 9 [1,0,4,0,8,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20172⟩, True.intro⟩, step20173⟩, True.intro⟩, step20174⟩, True.intro⟩, step20175⟩, True.intro⟩, step20176⟩, step20177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10723 : Forces 14 118 9 [1,0,4,0,0,8,7,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(580,p 0xdb66a9254a41c4a0c44f1883162882),(217,p 0xdb66a9254a41c4a0c44d1883122082),(942,p 0x6d5294926420e34910830e1882),(145,p 0x294a0a1082)] ?_
  decide +kernel

theorem step10724 : Forces 14 118 9 [1,0,4,0,0,0,7,8,6,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step10725 : Forces 14 118 9 [1,0,4,0,0,0,7,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10726 : Forces 14 118 9 [1,0,4,0,0,0,7,0,6,0,8,3,2] [] Required := by
  refine priced 10003 [(455,p 0x6cd524b94839344f1883162882),(454,p 0x6cc52499283913cb1483122082),(455,p 0x5ca524992838f3cb10830e1882),(454,p 0xa528990838f34910830e1882)] ?_
  decide +kernel

theorem step4586 : Forces 14 118 8 [1,0,4,0,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10720⟩, True.intro⟩, step10721⟩, step10722⟩, step10723⟩, True.intro⟩, step10724⟩, True.intro⟩, step10725⟩, step10726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4587 : Forces 14 118 8 [1,0,4,0,0,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10001 [(162,p 0x1b6cd5246a905554cf18831a3082),(73,p 0x1b6cd5246a905534cf18831a3082),(427,p 0x1b6cd5245a9055344d1883162882),(117,p 0x1b54a52452904cf34b1083122082),(353,p 0xdaa52924cf34b10830e1882),(500,p 0xdaa529244f34910830e1882),(30,p 0x14a50f34b10840e1882)] ?_
  decide +kernel

theorem step4588 : Forces 14 118 8 [1,0,4,0,0,0,0,0,6,7,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab49755544f1883162882),(263,p 0x1b356a1ab49755344f1883162882),(263,p 0x1b356a1ab49555344d1883162882),(264,p 0x1b356a1ab4955513cb1483122082),(263,p 0x113cd14a50e1882),(526,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4589 : Forces 14 118 8 [1,0,4,0,0,0,0,0,6,0,7,3,2] [] Required := by
  refine priced 10001 [(455,p 0xd9aa4954d344d1883162882),(454,p 0xd9aa4954d33cd1483122082),(455,p 0xb94a4934cf34b10830e1882),(454,p 0x14a51344f34910830e1882)] ?_
  decide +kernel

theorem step2041 : Forces 14 118 7 [1,0,4,0,0,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step4581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4582⟩, True.intro⟩, step4583⟩, step4584⟩, step4585⟩, step4586⟩, step4587⟩, True.intro⟩, step4588⟩, step4589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4590 : Forces 14 118 8 [1,0,4,0,0,0,0,0,0,6,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f1883162882),(2,p 0x366ad45554d13cd1083122082),(2,p 0x1ab5934d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4591 : Forces 14 118 8 [1,7,4,0,0,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2aaa289e58a41842082102),(1666,p 0xaa279a294a)] ?_
  decide +kernel

theorem step4592 : Forces 14 118 8 [1,0,4,7,0,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0x1b356a36aaaa9e39481ca31a3082),(232,p 0x1b356a36aaaa9e39481ca31a2882),(233,p 0x1b356a2eaa689e314814a3122082),(697,p 0x1b356a2aaa689a294814a3122082)] ?_
  decide +kernel

end Pure14L118
