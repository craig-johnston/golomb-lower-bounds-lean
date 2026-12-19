import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10580 : Forces 14 118 9 [1,0,4,0,6,0,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f1883162882),(2,p 0x1b6ca524aa688e628d1083122082),(2,p 0x1b294a2689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37160 : Forces 14 118 11 [1,8,4,0,6,0,0,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step37161 : Forces 14 118 11 [1,8,4,10,6,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step37162 : Forces 14 118 11 [1,8,4,0,6,10,0,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step70092 : Forces 14 118 12 [1,8,4,0,6,0,10,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70093 : Forces 14 118 12 [1,8,4,11,6,0,10,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step169185 : Forces 14 118 15 [1,8,4,0,6,11,10,0,7,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step169186 : Forces 14 118 15 [1,8,4,14,6,11,10,0,7,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step169187 : Forces 14 118 15 [1,8,4,0,6,11,10,14,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step169188 : Forces 14 118 15 [1,8,4,0,6,11,10,0,7,14,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step169189 : Forces 14 118 15 [1,8,4,0,6,11,10,0,7,0,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151909 : Forces 14 118 14 [1,8,4,0,6,11,10,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step169185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169187⟩, True.intro⟩, step169188⟩, step169189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116556 : Forces 14 118 13 [1,8,4,0,6,11,10,0,7,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151909
  decide +kernel

theorem step70094 : Forces 14 118 12 [1,8,4,0,6,11,10,0,7,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116556
  decide +kernel

theorem step169190 : Forces 14 118 15 [1,8,4,0,6,0,10,11,7,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169191 : Forces 14 118 15 [1,8,4,14,6,0,10,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step178212 : Forces 14 118 16 [1,8,4,0,6,14,10,11,7,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178213 : Forces 14 118 16 [1,8,4,15,6,14,10,11,7,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183648 : Forces 14 118 17 [1,8,4,0,6,14,10,11,7,15,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183649 : Forces 14 118 17 [1,8,4,16,6,14,10,11,7,15,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step183650 : Forces 14 118 17 [1,8,4,0,6,14,10,11,7,15,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178214 : Forces 14 118 16 [1,8,4,0,6,14,10,11,7,15,0,3,2] [] Required := by
  refine splitGap ?_ step183648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178215 : Forces 14 118 16 [1,8,4,0,6,14,10,11,7,0,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169192 : Forces 14 118 15 [1,8,4,0,6,14,10,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step178212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178214⟩, step178215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169193 : Forces 14 118 15 [1,8,4,0,6,0,10,11,7,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step169194 : Forces 14 118 15 [1,8,4,0,6,0,10,11,7,0,14,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94a48d18c5162106),(1,p 0x2a52923463142108)] ?_
  decide +kernel

theorem step151910 : Forces 14 118 14 [1,8,4,0,6,0,10,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step169190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169191⟩, True.intro⟩, step169192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169193⟩, step169194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116557 : Forces 14 118 13 [1,8,4,0,6,0,10,11,7,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151910
  decide +kernel

theorem step70095 : Forces 14 118 12 [1,8,4,0,6,0,10,11,7,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116557
  decide +kernel

theorem step70096 : Forces 14 118 12 [1,8,4,0,6,0,10,0,7,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e44831468c41852082902),(1,p 0x16b588420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step70097 : Forces 14 118 12 [1,8,4,0,6,0,10,0,7,0,11,3,2] [] Required := by
  refine priced 9998 [(333,p 0x1b35492a4a0e44731458a41852082902),(667,p 0x172949264a0e3c731458a41852082902),(333,p 0x172949264a0e3c731458a41842082102),(4000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step37163 : Forces 14 118 11 [1,8,4,0,6,0,10,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70093⟩, True.intro⟩, step70094⟩, True.intro⟩, step70095⟩, True.intro⟩, step70096⟩, step70097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70098 : Forces 14 118 12 [1,8,4,0,6,0,0,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step70099 : Forces 14 118 12 [1,8,4,11,6,0,0,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step70100 : Forces 14 118 12 [1,8,4,0,6,11,0,10,7,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step169195 : Forces 14 118 15 [1,8,4,0,6,0,11,10,7,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169196 : Forces 14 118 15 [1,8,4,14,6,0,11,10,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step178216 : Forces 14 118 16 [1,8,4,0,6,14,11,10,7,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178217 : Forces 14 118 16 [1,8,4,15,6,14,11,10,7,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183651 : Forces 14 118 17 [1,8,4,0,6,14,11,10,7,15,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183652 : Forces 14 118 17 [1,8,4,16,6,14,11,10,7,15,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step183653 : Forces 14 118 17 [1,8,4,0,6,14,11,10,7,15,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178218 : Forces 14 118 16 [1,8,4,0,6,14,11,10,7,15,0,3,2] [] Required := by
  refine splitGap ?_ step183651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178219 : Forces 14 118 16 [1,8,4,0,6,14,11,10,7,0,15,3,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step169197 : Forces 14 118 15 [1,8,4,0,6,14,11,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step178216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178218⟩, step178219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169198 : Forces 14 118 15 [1,8,4,0,6,0,11,10,7,14,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step169199 : Forces 14 118 15 [1,8,4,0,6,0,11,10,7,0,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151911 : Forces 14 118 14 [1,8,4,0,6,0,11,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step169195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169196⟩, True.intro⟩, step169197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169198⟩, step169199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116558 : Forces 14 118 13 [1,8,4,0,6,0,11,10,7,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151911
  decide +kernel

theorem step70101 : Forces 14 118 12 [1,8,4,0,6,0,11,10,7,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116558
  decide +kernel

theorem step70102 : Forces 14 118 12 [1,8,4,0,6,0,0,10,7,11,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70103 : Forces 14 118 12 [1,8,4,0,6,0,0,10,7,0,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0x1b294914a4113c631458a41842082102),(556,p 0xa94a49134631458a41842082102),(2222,p 0xa94a4913463142108),(556,p 0x14a5113463142108),(2777,p 0x52943c63182108)] ?_
  decide +kernel

theorem step37164 : Forces 14 118 11 [1,8,4,0,6,0,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70099⟩, True.intro⟩, step70100⟩, step70101⟩, True.intro⟩, True.intro⟩, step70102⟩, step70103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37165 : Forces 14 118 11 [1,8,4,0,6,0,0,0,7,10,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6cd5a86ad25d544831468c41852082902),(536,p 0x6cd5a86ad255344731468c41852082902),(178,p 0x6cd5a86ad25533c731458a41842082102),(2679,p 0x89e318c)] ?_
  decide +kernel

theorem step37166 : Forces 14 118 11 [1,8,4,0,6,0,0,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step19914 : Forces 14 118 10 [1,8,4,0,6,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step37160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37161⟩, True.intro⟩, step37162⟩, step37163⟩, step37164⟩, True.intro⟩, step37165⟩, step37166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10581 : Forces 14 118 9 [1,8,4,0,6,0,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step19914
  decide +kernel

theorem step10582 : Forces 14 118 9 [1,0,4,8,6,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398818c3162882),(2,p 0x6db29492a9a2398a18c4122082),(2,p 0xd94a51344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10583 : Forces 14 118 9 [1,0,4,0,6,8,0,0,7,0,0,3,2] [] Required := by
  refine priced 10004 [(162,p 0xdb66a926d528e612728f1c831a3082),(65,p 0xdb66a926d524e612728f1c831a3082),(163,p 0xdb66a9265524e612728f1c831a3082),(422,p 0xdb66a9255324e610728d1883162882),(324,p 0x36a94a49344739839ca10840e1882),(130,p 0xcaa52924cf1ce60e1882),(98,p 0xc94a5131ce70e1882),(130,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step19915 : Forces 14 118 10 [1,0,4,0,6,0,8,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70104 : Forces 14 118 12 [1,9,4,0,6,0,8,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70105 : Forces 14 118 12 [1,9,4,11,6,0,8,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step116559 : Forces 14 118 13 [1,9,4,0,6,11,8,0,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step116560 : Forces 14 118 13 [1,9,4,12,6,11,8,0,7,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step116561 : Forces 14 118 13 [1,9,4,0,6,11,8,12,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step116562 : Forces 14 118 13 [1,9,4,0,6,11,8,0,7,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step116563 : Forces 14 118 13 [1,9,4,0,6,11,8,0,7,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step70106 : Forces 14 118 12 [1,9,4,0,6,11,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step116559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116561⟩, True.intro⟩, step116562⟩, step116563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116564 : Forces 14 118 13 [1,9,4,0,6,0,8,11,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step116565 : Forces 14 118 13 [1,9,4,12,6,0,8,11,7,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step116566 : Forces 14 118 13 [1,9,4,0,6,12,8,11,7,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step116567 : Forces 14 118 13 [1,9,4,0,6,0,8,11,7,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step116568 : Forces 14 118 13 [1,9,4,0,6,0,8,11,7,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x529418c6122106),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step70107 : Forces 14 118 12 [1,9,4,0,6,0,8,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step116564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116565⟩, True.intro⟩, step116566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116567⟩, step116568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70108 : Forces 14 118 12 [1,9,4,0,6,0,8,0,7,11,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831468c41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step70109 : Forces 14 118 12 [1,9,4,0,6,0,8,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37167 : Forces 14 118 11 [1,9,4,0,6,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70105⟩, True.intro⟩, step70106⟩, True.intro⟩, step70107⟩, True.intro⟩, step70108⟩, step70109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19916 : Forces 14 118 10 [1,9,4,0,6,0,8,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37167
  decide +kernel

theorem step19917 : Forces 14 118 10 [1,0,4,9,6,0,8,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19918 : Forces 14 118 10 [1,0,4,0,6,9,8,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step19919 : Forces 14 118 10 [1,0,4,0,6,0,8,9,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step19920 : Forces 14 118 10 [1,0,4,0,6,0,8,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step19921 : Forces 14 118 10 [1,0,4,0,6,0,8,0,7,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10584 : Forces 14 118 9 [1,0,4,0,6,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step19915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19916⟩, True.intro⟩, step19917⟩, True.intro⟩, step19918⟩, True.intro⟩, step19919⟩, True.intro⟩, step19920⟩, step19921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10585 : Forces 14 118 9 [1,0,4,0,6,0,0,8,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d482a992628d1883162882),(1,p 0x6d529492278c628b10830e1882)] ?_
  decide +kernel

theorem step10586 : Forces 14 118 9 [1,0,4,0,6,0,0,0,7,8,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10587 : Forces 14 118 9 [1,0,4,0,6,0,0,0,7,0,8,3,2] [] Required := by
  refine priced 10001 [(162,p 0x6cd524daa990628d1883162882),(520,p 0x6cd524aa6990628d1883162882),(519,p 0x6ca5249a678e628b14830e1882),(520,p 0xa5289a278c628910830e1882),(65,p 0x294a2689e318a10840e1882),(32,p 0x52944cf18c60e1882)] ?_
  decide +kernel

theorem step4551 : Forces 14 118 8 [1,0,4,0,6,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10581⟩, True.intro⟩, step10582⟩, True.intro⟩, step10583⟩, step10584⟩, step10585⟩, True.intro⟩, step10586⟩, step10587⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
