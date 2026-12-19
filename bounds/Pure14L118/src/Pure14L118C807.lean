import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10986 : Forces 14 118 9 [1,0,7,0,4,0,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38319 : Forces 14 118 11 [1,8,7,0,4,0,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step38320 : Forces 14 118 11 [1,8,7,10,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step38321 : Forces 14 118 11 [1,8,7,0,4,10,0,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x6db35492ea92730939478c41862083102),(384,p 0x6db35492ea92730939478c41852082902),(769,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step72567 : Forces 14 118 12 [1,8,7,0,4,0,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72568 : Forces 14 118 12 [1,8,7,11,4,0,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72569 : Forces 14 118 12 [1,8,7,0,4,11,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119619 : Forces 14 118 13 [1,8,7,0,4,0,10,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119620 : Forces 14 118 13 [1,8,7,12,4,0,10,11,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step119621 : Forces 14 118 13 [1,8,7,0,4,12,10,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119622 : Forces 14 118 13 [1,8,7,0,4,0,10,11,6,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119623 : Forces 14 118 13 [1,8,7,0,4,0,10,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72570 : Forces 14 118 12 [1,8,7,0,4,0,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step119619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119620⟩, True.intro⟩, step119621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119622⟩, step119623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72571 : Forces 14 118 12 [1,8,7,0,4,0,10,0,6,11,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x366ad435692e520e4c931478c41852082902),(1,p 0x366ad435692e520e4c931468c41852082902),(2,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x6ad621081a318a)] ?_
  decide +kernel

theorem step72572 : Forces 14 118 12 [1,8,7,0,4,0,10,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38322 : Forces 14 118 11 [1,8,7,0,4,0,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72568⟩, True.intro⟩, step72569⟩, True.intro⟩, step72570⟩, True.intro⟩, step72571⟩, step72572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38323 : Forces 14 118 11 [1,8,7,0,4,0,0,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step38324 : Forces 14 118 11 [1,8,7,0,4,0,0,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step38325 : Forces 14 118 11 [1,8,7,0,4,0,0,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20649 : Forces 14 118 10 [1,8,7,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38320⟩, True.intro⟩, step38321⟩, step38322⟩, step38323⟩, True.intro⟩, step38324⟩, step38325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10987 : Forces 14 118 9 [1,8,7,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20649
  decide +kernel

theorem step10988 : Forces 14 118 9 [1,0,7,8,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10989 : Forces 14 118 9 [1,0,7,0,4,8,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step20650 : Forces 14 118 10 [1,0,7,0,4,0,8,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72573 : Forces 14 118 12 [1,9,7,0,4,0,8,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72574 : Forces 14 118 12 [1,9,7,11,4,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72575 : Forces 14 118 12 [1,9,7,0,4,11,8,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa495290712830941478c41852082902),(385,p 0xdb252924c841c2908),(384,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step72576 : Forces 14 118 12 [1,9,7,0,4,0,8,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step72577 : Forces 14 118 12 [1,9,7,0,4,0,8,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72578 : Forces 14 118 12 [1,9,7,0,4,0,8,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38326 : Forces 14 118 11 [1,9,7,0,4,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72574⟩, True.intro⟩, step72575⟩, True.intro⟩, step72576⟩, True.intro⟩, step72577⟩, step72578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20651 : Forces 14 118 10 [1,9,7,0,4,0,8,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38326
  decide +kernel

theorem step20652 : Forces 14 118 10 [1,0,7,9,4,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20653 : Forces 14 118 10 [1,0,7,0,4,9,8,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20654 : Forces 14 118 10 [1,0,7,0,4,0,8,9,6,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20655 : Forces 14 118 10 [1,0,7,0,4,0,8,0,6,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20656 : Forces 14 118 10 [1,0,7,0,4,0,8,0,6,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x366a925ca41c992628f1883162882)] ?_
  decide +kernel

theorem step10990 : Forces 14 118 9 [1,0,7,0,4,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20651⟩, True.intro⟩, step20652⟩, True.intro⟩, step20653⟩, True.intro⟩, step20654⟩, True.intro⟩, step20655⟩, step20656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10991 : Forces 14 118 9 [1,0,7,0,4,0,0,8,6,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xdb66a9231482a992628f1883162882),(425,p 0xdb66a922d482a992628f1883162882),(213,p 0xdb66a922d482a992628d1883162882),(213,p 0x1b294a2268c628b10830e1882),(213,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step10992 : Forces 14 118 9 [1,0,7,0,4,0,0,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10993 : Forces 14 118 9 [1,0,7,0,4,0,0,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(185,p 0x6cd524daa992628f1883162882),(648,p 0x6cd524aa6990628d1883162882),(139,p 0x6cb5249a678e628b14830e1882),(232,p 0x64a5249a678e628b14830e1882),(648,p 0x44f18c60a1082),(278,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step4675 : Forces 14 118 8 [1,0,7,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10987⟩, True.intro⟩, step10988⟩, True.intro⟩, step10989⟩, step10990⟩, step10991⟩, True.intro⟩, step10992⟩, step10993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4676 : Forces 14 118 8 [1,0,0,7,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(11,p 0x1b6cd524daa992628931079a3082),(723,p 0x1b6cd524baa99062873106962882),(234,p 0x1b6cc524aa699062873105962882),(33,p 0x6ca5289a678c62863105922082),(67,p 0xd5ac9a268c628631048a1082),(89,p 0x1ab59344631838a1082),(67,p 0x1ab5933c631838a1082)] ?_
  decide +kernel

theorem step4677 : Forces 14 118 8 [1,0,0,0,4,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1b6cd524daa49cc24e51e69a3082),(208,p 0x1b6cd524aa649cc24e51e6962882),(208,p 0x1b6cd524aa649cc24e51e6922082),(417,p 0x1b54a52499e39cc1ce51238e1882)] ?_
  decide +kernel

theorem step10994 : Forces 14 118 9 [1,0,0,0,4,0,7,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38327 : Forces 14 118 11 [1,8,0,0,4,0,7,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72579 : Forces 14 118 12 [1,8,10,0,4,0,7,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72580 : Forces 14 118 12 [1,8,10,11,4,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72581 : Forces 14 118 12 [1,8,10,0,4,11,7,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step72582 : Forces 14 118 12 [1,8,10,0,4,0,7,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step72583 : Forces 14 118 12 [1,8,10,0,4,0,7,0,6,11,0,3,2] [] Required := by
  refine priced 73 [(3,p 0x366ad435692a520e4c931478c41852082902),(4,p 0x366ad435692a520e4c831468a41852082902),(1,p 0x6cd5a8992838f1cc5162106),(1,p 0x1b2d6a26420e3c73142108)] ?_
  decide +kernel

theorem step119624 : Forces 14 118 13 [1,8,10,0,4,0,7,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119625 : Forces 14 118 13 [1,8,10,12,4,0,7,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119626 : Forces 14 118 13 [1,8,10,0,4,12,7,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119627 : Forces 14 118 13 [1,8,10,0,4,0,7,12,6,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119628 : Forces 14 118 13 [1,8,10,0,4,0,7,0,6,12,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step72584 : Forces 14 118 12 [1,8,10,0,4,0,7,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step119624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119625⟩, True.intro⟩, step119626⟩, True.intro⟩, step119627⟩, True.intro⟩, step119628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38328 : Forces 14 118 11 [1,8,10,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step72579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72580⟩, True.intro⟩, step72581⟩, True.intro⟩, step72582⟩, True.intro⟩, step72583⟩, step72584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38329 : Forces 14 118 11 [1,8,0,10,4,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step38330 : Forces 14 118 11 [1,8,0,0,4,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 9997 [(658,p 0x6db35492e520e250612828f34518828c2),(131,p 0x6db35492a4a0e250610828f34518828c2),(264,p 0x1b5ca524990838b1c318818c2),(131,p 0x1b54a524990838b1c318818c2),(263,p 0x6d5294912840b1c318818c2)] ?_
  decide +kernel

theorem step38331 : Forces 14 118 11 [1,8,0,0,4,0,7,10,6,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6db354918a40a51c992628f34518828c2),(416,p 0x6db354916a40a51c992628f34518828c2),(417,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step38332 : Forces 14 118 11 [1,8,0,0,4,0,7,0,6,10,0,3,2] [] Required := by
  refine priced 10001 [(412,p 0x6cd5a86ad25ca41c992628f34518828c2),(103,p 0x6cd5a86ad25ca41c990628f34518828c2),(413,p 0x6cd5a86ad25ca41c990628f2c518828c2),(103,p 0x6cd5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step72585 : Forces 14 118 12 [1,8,0,0,4,0,7,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step119629 : Forces 14 118 13 [1,8,11,0,4,0,7,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119630 : Forces 14 118 13 [1,8,11,12,4,0,7,0,6,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step119631 : Forces 14 118 13 [1,8,11,0,4,12,7,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step119632 : Forces 14 118 13 [1,8,11,0,4,0,7,12,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step119633 : Forces 14 118 13 [1,8,11,0,4,0,7,0,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step72586 : Forces 14 118 12 [1,8,11,0,4,0,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step119629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119630⟩, True.intro⟩, step119631⟩, True.intro⟩, step119632⟩, True.intro⟩, step119633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72587 : Forces 14 118 12 [1,8,0,11,4,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step72588 : Forces 14 118 12 [1,8,0,0,4,11,7,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step72589 : Forces 14 118 12 [1,8,0,0,4,0,7,11,6,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b354916a40a51c992628f34518828c2)] ?_
  decide +kernel

theorem step72590 : Forces 14 118 12 [1,8,0,0,4,0,7,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38333 : Forces 14 118 11 [1,8,0,0,4,0,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step72585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72586⟩, step72587⟩, True.intro⟩, step72588⟩, True.intro⟩, step72589⟩, True.intro⟩, step72590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20657 : Forces 14 118 10 [1,8,0,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38328⟩, step38329⟩, True.intro⟩, step38330⟩, True.intro⟩, step38331⟩, True.intro⟩, step38332⟩, step38333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10995 : Forces 14 118 9 [1,8,0,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20657
  decide +kernel

theorem step10996 : Forces 14 118 9 [1,0,8,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xdb66a925ca41c992628f1883162882),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10997 : Forces 14 118 9 [1,0,0,8,4,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step10998 : Forces 14 118 9 [1,0,0,0,4,8,7,0,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a925ca41c4a0c21051e6962882),(1,p 0x36a94a49321071638e1882)] ?_
  decide +kernel

theorem step10999 : Forces 14 118 9 [1,0,0,0,4,0,7,8,6,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11000 : Forces 14 118 9 [1,0,0,0,4,0,7,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11001 : Forces 14 118 9 [1,0,0,0,4,0,7,0,6,0,8,3,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd524b94839324c51e6962882),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step4678 : Forces 14 118 8 [1,0,0,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10995⟩, step10996⟩, step10997⟩, True.intro⟩, step10998⟩, True.intro⟩, step10999⟩, True.intro⟩, step11000⟩, step11001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4679 : Forces 14 118 8 [1,0,0,0,4,0,0,7,6,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4680 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,7,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab49755320c51e6962882),(217,p 0x1ab59344f18c51238e1882)] ?_
  decide +kernel

theorem step4681 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,0,7,3,2] [] Required := by
  refine priced 10001 [(227,p 0xd9aa49b55324c51e6962882),(228,p 0xd9aa49955324c51e6962882),(227,p 0xd9aa4974d320c51e6962882),(227,p 0xd9aa4954d11cc51a5922082),(909,p 0x44f18c61238a1082),(455,p 0x3c631838a1082),(227,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4682 : Forces 14 118 8 [1,0,0,0,4,0,0,0,0,6,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20658 : Forces 14 118 10 [1,7,0,0,4,0,0,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step38334 : Forces 14 118 11 [1,7,9,0,4,0,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step38335 : Forces 14 118 11 [1,7,9,10,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step72591 : Forces 14 118 12 [1,7,9,0,4,10,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72592 : Forces 14 118 12 [1,7,9,11,4,10,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step119634 : Forces 14 118 13 [1,7,9,0,4,10,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119635 : Forces 14 118 13 [1,7,9,12,4,10,11,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step153672 : Forces 14 118 14 [1,7,9,0,4,10,11,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153673 : Forces 14 118 14 [1,7,9,13,4,10,11,12,0,6,0,3,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step153674 : Forces 14 118 14 [1,7,9,0,4,10,11,12,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153675 : Forces 14 118 14 [1,7,9,0,4,10,11,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119636 : Forces 14 118 13 [1,7,9,0,4,10,11,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153674⟩, True.intro⟩, step153675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153676 : Forces 14 118 14 [1,7,9,0,4,10,11,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153677 : Forces 14 118 14 [1,7,9,13,4,10,11,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153678 : Forces 14 118 14 [1,7,9,0,4,10,11,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153679 : Forces 14 118 14 [1,7,9,0,4,10,11,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119637 : Forces 14 118 13 [1,7,9,0,4,10,11,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153678⟩, True.intro⟩, True.intro⟩, step153679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119638 : Forces 14 118 13 [1,7,9,0,4,10,11,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72593 : Forces 14 118 12 [1,7,9,0,4,10,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119636⟩, step119637⟩, True.intro⟩, step119638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119639 : Forces 14 118 13 [1,7,9,0,4,10,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119640 : Forces 14 118 13 [1,7,9,12,4,10,0,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153680 : Forces 14 118 14 [1,7,9,0,4,10,12,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153681 : Forces 14 118 14 [1,7,9,13,4,10,12,11,0,6,0,3,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step178920 : Forces 14 118 16 [1,7,9,0,4,10,12,11,13,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178921 : Forces 14 118 16 [1,7,9,15,4,10,12,11,13,6,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step178922 : Forces 14 118 16 [1,7,9,0,4,10,12,11,13,6,15,3,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step170138 : Forces 14 118 15 [1,7,9,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step178920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153682 : Forces 14 118 14 [1,7,9,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170138
  decide +kernel

theorem step153683 : Forces 14 118 14 [1,7,9,0,4,10,12,11,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119641 : Forces 14 118 13 [1,7,9,0,4,10,12,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153682⟩, True.intro⟩, step153683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153684 : Forces 14 118 14 [1,7,9,0,4,10,0,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153685 : Forces 14 118 14 [1,7,9,13,4,10,0,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step153686 : Forces 14 118 14 [1,7,9,0,4,10,13,11,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153687 : Forces 14 118 14 [1,7,9,0,4,10,0,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119642 : Forces 14 118 13 [1,7,9,0,4,10,0,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153685⟩, True.intro⟩, True.intro⟩, step153686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119643 : Forces 14 118 13 [1,7,9,0,4,10,0,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72594 : Forces 14 118 12 [1,7,9,0,4,10,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119640⟩, True.intro⟩, True.intro⟩, step119641⟩, True.intro⟩, step119642⟩, True.intro⟩, step119643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72595 : Forces 14 118 12 [1,7,9,0,4,10,0,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72596 : Forces 14 118 12 [1,7,9,0,4,10,0,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38336 : Forces 14 118 11 [1,7,9,0,4,10,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72592⟩, True.intro⟩, True.intro⟩, step72593⟩, step72594⟩, step72595⟩, True.intro⟩, step72596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72597 : Forces 14 118 12 [1,7,9,0,4,0,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72598 : Forces 14 118 12 [1,7,9,11,4,0,10,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step119644 : Forces 14 118 13 [1,7,9,0,4,11,10,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119645 : Forces 14 118 13 [1,7,9,12,4,11,10,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step153688 : Forces 14 118 14 [1,7,9,0,4,11,10,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153689 : Forces 14 118 14 [1,7,9,13,4,11,10,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step153690 : Forces 14 118 14 [1,7,9,0,4,11,10,12,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153691 : Forces 14 118 14 [1,7,9,0,4,11,10,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119646 : Forces 14 118 13 [1,7,9,0,4,11,10,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153690⟩, True.intro⟩, step153691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153692 : Forces 14 118 14 [1,7,9,0,4,11,10,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153693 : Forces 14 118 14 [1,7,9,13,4,11,10,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153694 : Forces 14 118 14 [1,7,9,0,4,11,10,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153695 : Forces 14 118 14 [1,7,9,0,4,11,10,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119647 : Forces 14 118 13 [1,7,9,0,4,11,10,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153694⟩, True.intro⟩, True.intro⟩, step153695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119648 : Forces 14 118 13 [1,7,9,0,4,11,10,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72599 : Forces 14 118 12 [1,7,9,0,4,11,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119646⟩, step119647⟩, True.intro⟩, step119648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119649 : Forces 14 118 13 [1,7,9,0,4,0,10,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119650 : Forces 14 118 13 [1,7,9,12,4,0,10,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step119651 : Forces 14 118 13 [1,7,9,0,4,12,10,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153696 : Forces 14 118 14 [1,7,9,0,4,0,10,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153697 : Forces 14 118 14 [1,7,9,13,4,0,10,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step153698 : Forces 14 118 14 [1,7,9,0,4,13,10,11,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153699 : Forces 14 118 14 [1,7,9,0,4,0,10,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119652 : Forces 14 118 13 [1,7,9,0,4,0,10,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153697⟩, True.intro⟩, step153698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119653 : Forces 14 118 13 [1,7,9,0,4,0,10,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72600 : Forces 14 118 12 [1,7,9,0,4,0,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119650⟩, True.intro⟩, step119651⟩, True.intro⟩, True.intro⟩, step119652⟩, True.intro⟩, step119653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72601 : Forces 14 118 12 [1,7,9,0,4,0,10,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72602 : Forces 14 118 12 [1,7,9,0,4,0,10,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38337 : Forces 14 118 11 [1,7,9,0,4,0,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72598⟩, True.intro⟩, step72599⟩, True.intro⟩, step72600⟩, step72601⟩, True.intro⟩, step72602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72603 : Forces 14 118 12 [1,7,9,0,4,0,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72604 : Forces 14 118 12 [1,7,9,11,4,0,0,10,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119654 : Forces 14 118 13 [1,7,9,0,4,11,0,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119655 : Forces 14 118 13 [1,7,9,12,4,11,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153700 : Forces 14 118 14 [1,7,9,0,4,11,12,10,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153701 : Forces 14 118 14 [1,7,9,13,4,11,12,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step153702 : Forces 14 118 14 [1,7,9,0,4,11,12,10,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153703 : Forces 14 118 14 [1,7,9,0,4,11,12,10,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119656 : Forces 14 118 13 [1,7,9,0,4,11,12,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153702⟩, True.intro⟩, step153703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153704 : Forces 14 118 14 [1,7,9,0,4,11,0,10,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153705 : Forces 14 118 14 [1,7,9,13,4,11,0,10,12,6,0,3,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step153706 : Forces 14 118 14 [1,7,9,0,4,11,13,10,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step153707 : Forces 14 118 14 [1,7,9,0,4,11,0,10,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119657 : Forces 14 118 13 [1,7,9,0,4,11,0,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153705⟩, True.intro⟩, True.intro⟩, step153706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119658 : Forces 14 118 13 [1,7,9,0,4,11,0,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72605 : Forces 14 118 12 [1,7,9,0,4,11,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119655⟩, True.intro⟩, True.intro⟩, step119656⟩, True.intro⟩, step119657⟩, True.intro⟩, step119658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119659 : Forces 14 118 13 [1,7,9,0,4,0,11,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119660 : Forces 14 118 13 [1,7,9,12,4,0,11,10,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step119661 : Forces 14 118 13 [1,7,9,0,4,12,11,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153708 : Forces 14 118 14 [1,7,9,0,4,0,11,10,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153709 : Forces 14 118 14 [1,7,9,13,4,0,11,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step153710 : Forces 14 118 14 [1,7,9,0,4,13,11,10,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step153711 : Forces 14 118 14 [1,7,9,0,4,0,11,10,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119662 : Forces 14 118 13 [1,7,9,0,4,0,11,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153709⟩, True.intro⟩, step153710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119663 : Forces 14 118 13 [1,7,9,0,4,0,11,10,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72606 : Forces 14 118 12 [1,7,9,0,4,0,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119660⟩, True.intro⟩, step119661⟩, True.intro⟩, True.intro⟩, step119662⟩, True.intro⟩, step119663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72607 : Forces 14 118 12 [1,7,9,0,4,0,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72608 : Forces 14 118 12 [1,7,9,0,4,0,0,10,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38338 : Forces 14 118 11 [1,7,9,0,4,0,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72604⟩, True.intro⟩, step72605⟩, step72606⟩, True.intro⟩, step72607⟩, True.intro⟩, step72608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38339 : Forces 14 118 11 [1,7,9,0,4,0,0,0,10,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step38340 : Forces 14 118 11 [1,7,9,0,4,0,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step20659 : Forces 14 118 10 [1,7,9,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38335⟩, True.intro⟩, step38336⟩, step38337⟩, step38338⟩, step38339⟩, True.intro⟩, step38340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20660 : Forces 14 118 10 [1,7,0,9,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2),(111,p 0xd5ac89e318c)] ?_
  decide +kernel

end Pure14L118
