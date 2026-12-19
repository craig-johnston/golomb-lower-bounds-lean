import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7777 : Forces 14 118 9 [1,3,0,0,6,0,0,0,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step29801 : Forces 14 118 11 [1,3,8,0,6,0,0,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step29802 : Forces 14 118 11 [1,3,8,10,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step29803 : Forces 14 118 11 [1,3,8,0,6,10,0,0,5,0,0,7,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(357,p 0x65529492239ce)] ?_
  decide +kernel

theorem step137415 : Forces 14 118 14 [1,3,8,0,6,0,10,0,5,0,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step137416 : Forces 14 118 14 [1,3,8,13,6,0,10,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step137417 : Forces 14 118 14 [1,3,8,0,6,13,10,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290712830941478c41862083102),(1539,p 0x5ca5284210)] ?_
  decide +kernel

theorem step163515 : Forces 14 118 15 [1,3,8,0,6,0,10,13,5,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step163516 : Forces 14 118 15 [1,3,8,14,6,0,10,13,5,0,0,7,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step163517 : Forces 14 118 15 [1,3,8,0,6,14,10,13,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x6db354916a40a51c78c41862083102),(1539,p 0x2e5294)] ?_
  decide +kernel

theorem step163518 : Forces 14 118 15 [1,3,8,0,6,0,10,13,5,14,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a45ad04c931478c41862083102),(3,p 0x6cd5a86ad24c831468a41852082902),(3,p 0xb5ac318c)] ?_
  decide +kernel

theorem step163519 : Forces 14 118 15 [1,3,8,0,6,0,10,13,5,0,14,7,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step137418 : Forces 14 118 14 [1,3,8,0,6,0,10,13,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step163515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163516⟩, True.intro⟩, step163517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163518⟩, step163519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137419 : Forces 14 118 14 [1,3,8,0,6,0,10,0,5,13,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c831468c41852082902),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step137420 : Forces 14 118 14 [1,3,8,0,6,0,10,0,5,0,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step95157 : Forces 14 118 13 [1,3,8,0,6,0,10,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step137415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137416⟩, True.intro⟩, step137417⟩, True.intro⟩, step137418⟩, True.intro⟩, step137419⟩, step137420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55083 : Forces 14 118 12 [1,3,8,0,6,0,10,0,5,0,0,7,2] [] Required := by
  refine advance 0 3 ?_ step95157
  decide +kernel

theorem step29804 : Forces 14 118 11 [1,3,8,0,6,0,10,0,5,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step55083
  decide +kernel

theorem step29805 : Forces 14 118 11 [1,3,8,0,6,0,0,10,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step29806 : Forces 14 118 11 [1,3,8,0,6,0,0,0,5,10,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x6cd5a86ad25554c731468a41852082902),(1,p 0x2d6b2679a318a),(1,p 0x2d6b2279a318a),(1,p 0x2279a318a)] ?_
  decide +kernel

theorem step29807 : Forces 14 118 11 [1,3,8,0,6,0,0,0,5,0,10,7,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x14a5133c63182108),(2500,p 0x1e318c)] ?_
  decide +kernel

theorem step16045 : Forces 14 118 10 [1,3,8,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29802⟩, True.intro⟩, step29803⟩, step29804⟩, step29805⟩, True.intro⟩, step29806⟩, step29807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7778 : Forces 14 118 9 [1,3,8,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16045
  decide +kernel

theorem step7779 : Forces 14 118 9 [1,3,0,8,6,0,0,0,5,0,0,7,2] [] Required := by
  refine priced 9999 [(177,p 0xdb66a925d54c9314418834618830c2),(708,p 0xdb66a925d54c8314398834518828c2),(88,p 0xdae52924d33c731431882c518828c2),(354,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step29808 : Forces 14 118 11 [1,3,0,0,6,8,0,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step29809 : Forces 14 118 11 [1,3,10,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29810 : Forces 14 118 11 [1,3,0,10,6,8,0,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step29811 : Forces 14 118 11 [1,3,0,0,6,8,10,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35492e520e250612828f34618830c2),(357,p 0x6db35492e520e250612828f34518828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step29812 : Forces 14 118 11 [1,3,0,0,6,8,0,10,5,0,0,7,2] [] Required := by
  refine priced 9997 [(588,p 0x6db354918a41524e612728f34618830c2),(196,p 0x6db354916a41524e612728f2c518828c2),(392,p 0x1b54a52488e73091c318818c2),(197,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step29813 : Forces 14 118 11 [1,3,0,0,6,8,0,0,5,10,0,7,2] [] Required := by
  refine priced 9998 [(298,p 0x6cd5a86ad26d528e612728f34618830c2),(535,p 0x6cd5a86ad25d524e610728f34518828c2),(238,p 0x365ad44cf1ce60e72891c318818c2),(119,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step55084 : Forces 14 118 12 [1,3,0,0,6,8,0,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step55085 : Forces 14 118 12 [1,3,11,0,6,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step55086 : Forces 14 118 12 [1,3,0,11,6,8,0,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step55087 : Forces 14 118 12 [1,3,0,0,6,8,11,0,5,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step55088 : Forces 14 118 12 [1,3,0,0,6,8,0,11,5,0,10,7,2] [] Required := by
  refine priced 9999 [(357,p 0x1b35491aa41524e612728f34618830c2),(357,p 0x1b354916a41524e612728f34518828c2),(715,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step55089 : Forces 14 118 12 [1,3,0,0,6,8,0,0,5,11,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step29814 : Forces 14 118 11 [1,3,0,0,6,8,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55085⟩, step55086⟩, True.intro⟩, True.intro⟩, step55087⟩, step55088⟩, True.intro⟩, step55089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16046 : Forces 14 118 10 [1,3,0,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29809⟩, step29810⟩, True.intro⟩, True.intro⟩, step29811⟩, step29812⟩, True.intro⟩, step29813⟩, step29814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7780 : Forces 14 118 9 [1,3,0,0,6,8,0,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16046
  decide +kernel

theorem step29815 : Forces 14 118 11 [1,3,0,0,6,0,8,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55090 : Forces 14 118 12 [1,3,10,0,6,0,8,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55091 : Forces 14 118 12 [1,3,10,11,6,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step95158 : Forces 14 118 13 [1,3,10,0,6,11,8,0,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95159 : Forces 14 118 13 [1,3,10,12,6,11,8,0,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step95160 : Forces 14 118 13 [1,3,10,0,6,11,8,12,5,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step95161 : Forces 14 118 13 [1,3,10,0,6,11,8,0,5,12,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step95162 : Forces 14 118 13 [1,3,10,0,6,11,8,0,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step55092 : Forces 14 118 12 [1,3,10,0,6,11,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95160⟩, True.intro⟩, step95161⟩, step95162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95163 : Forces 14 118 13 [1,3,10,0,6,0,8,11,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step95164 : Forces 14 118 13 [1,3,10,12,6,0,8,11,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step95165 : Forces 14 118 13 [1,3,10,0,6,12,8,11,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step95166 : Forces 14 118 13 [1,3,10,0,6,0,8,11,5,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step95167 : Forces 14 118 13 [1,3,10,0,6,0,8,11,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step55093 : Forces 14 118 12 [1,3,10,0,6,0,8,11,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95164⟩, True.intro⟩, step95165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95166⟩, step95167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95168 : Forces 14 118 13 [1,3,10,0,6,0,8,0,5,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step95169 : Forces 14 118 13 [1,3,10,12,6,0,8,0,5,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174813 : Forces 14 118 16 [1,3,10,0,6,12,8,0,5,11,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174814 : Forces 14 118 16 [1,3,10,15,6,12,8,0,5,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step174815 : Forces 14 118 16 [1,3,10,0,6,12,8,15,5,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174816 : Forces 14 118 16 [1,3,10,0,6,12,8,0,5,11,15,7,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step163520 : Forces 14 118 15 [1,3,10,0,6,12,8,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step174813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174815⟩, True.intro⟩, True.intro⟩, step174816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137421 : Forces 14 118 14 [1,3,10,0,6,12,8,0,5,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step163520
  decide +kernel

theorem step95170 : Forces 14 118 13 [1,3,10,0,6,12,8,0,5,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step137421
  decide +kernel

theorem step95171 : Forces 14 118 13 [1,3,10,0,6,0,8,12,5,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step95172 : Forces 14 118 13 [1,3,10,0,6,0,8,0,5,11,12,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x2a520e4c731468a41852082902),(526,p 0x26420e3c63142108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step55094 : Forces 14 118 12 [1,3,10,0,6,0,8,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step95168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95169⟩, True.intro⟩, step95170⟩, True.intro⟩, step95171⟩, True.intro⟩, True.intro⟩, step95172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95173 : Forces 14 118 13 [1,3,10,0,6,0,8,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step95174 : Forces 14 118 13 [1,3,10,12,6,0,8,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step95175 : Forces 14 118 13 [1,3,10,0,6,12,8,0,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step95176 : Forces 14 118 13 [1,3,10,0,6,0,8,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step95177 : Forces 14 118 13 [1,3,10,0,6,0,8,0,5,12,11,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x2a520e4c731468a41852082902),(526,p 0x26420e3c63142108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step55095 : Forces 14 118 12 [1,3,10,0,6,0,8,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95174⟩, True.intro⟩, step95175⟩, True.intro⟩, step95176⟩, True.intro⟩, step95177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29816 : Forces 14 118 11 [1,3,10,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55091⟩, True.intro⟩, step55092⟩, True.intro⟩, step55093⟩, True.intro⟩, step55094⟩, step55095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29817 : Forces 14 118 11 [1,3,0,10,6,0,8,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2),(556,p 0xb5ac4210)] ?_
  decide +kernel

theorem step55096 : Forces 14 118 12 [1,3,0,0,6,10,8,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step95178 : Forces 14 118 13 [1,3,11,0,6,10,8,0,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95179 : Forces 14 118 13 [1,3,11,12,6,10,8,0,5,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step95180 : Forces 14 118 13 [1,3,11,0,6,10,8,12,5,0,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a40a51c78c41852082902),(217,p 0x6ca5282108)] ?_
  decide +kernel

theorem step137422 : Forces 14 118 14 [1,3,11,0,6,10,8,0,5,12,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step137423 : Forces 14 118 14 [1,3,11,13,6,10,8,0,5,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step137424 : Forces 14 118 14 [1,3,11,0,6,10,8,13,5,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137425 : Forces 14 118 14 [1,3,11,0,6,10,8,0,5,12,13,7,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step95181 : Forces 14 118 13 [1,3,11,0,6,10,8,0,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step137422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137424⟩, True.intro⟩, True.intro⟩, step137425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137426 : Forces 14 118 14 [1,3,11,0,6,10,8,0,5,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137427 : Forces 14 118 14 [1,3,11,13,6,10,8,0,5,0,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step137428 : Forces 14 118 14 [1,3,11,0,6,10,8,13,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step137429 : Forces 14 118 14 [1,3,11,0,6,10,8,0,5,13,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step95182 : Forces 14 118 13 [1,3,11,0,6,10,8,0,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step137426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137428⟩, True.intro⟩, step137429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55097 : Forces 14 118 12 [1,3,11,0,6,10,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95180⟩, True.intro⟩, step95181⟩, step95182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55098 : Forces 14 118 12 [1,3,0,11,6,10,8,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step55099 : Forces 14 118 12 [1,3,0,0,6,10,8,11,5,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55100 : Forces 14 118 12 [1,3,0,0,6,10,8,0,5,11,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step55101 : Forces 14 118 12 [1,3,0,0,6,10,8,0,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step29818 : Forces 14 118 11 [1,3,0,0,6,10,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55097⟩, step55098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55099⟩, True.intro⟩, step55100⟩, step55101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29819 : Forces 14 118 11 [1,3,0,0,6,0,8,10,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step29820 : Forces 14 118 11 [1,3,0,0,6,0,8,0,5,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step55102 : Forces 14 118 12 [1,3,0,0,6,0,8,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step95183 : Forces 14 118 13 [1,3,11,0,6,0,8,0,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step95184 : Forces 14 118 13 [1,3,11,12,6,0,8,0,5,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step137430 : Forces 14 118 14 [1,3,11,0,6,12,8,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137431 : Forces 14 118 14 [1,3,11,13,6,12,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137432 : Forces 14 118 14 [1,3,11,0,6,12,8,13,5,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137433 : Forces 14 118 14 [1,3,11,0,6,12,8,0,5,13,10,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step95185 : Forces 14 118 13 [1,3,11,0,6,12,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137432⟩, True.intro⟩, step137433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95186 : Forces 14 118 13 [1,3,11,0,6,0,8,12,5,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95187 : Forces 14 118 13 [1,3,11,0,6,0,8,0,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55103 : Forces 14 118 12 [1,3,11,0,6,0,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95184⟩, True.intro⟩, step95185⟩, True.intro⟩, step95186⟩, True.intro⟩, step95187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55104 : Forces 14 118 12 [1,3,0,11,6,0,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step55105 : Forces 14 118 12 [1,3,0,0,6,11,8,0,5,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step55106 : Forces 14 118 12 [1,3,0,0,6,0,8,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55107 : Forces 14 118 12 [1,3,0,0,6,0,8,0,5,11,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step29821 : Forces 14 118 11 [1,3,0,0,6,0,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55103⟩, step55104⟩, True.intro⟩, step55105⟩, True.intro⟩, step55106⟩, True.intro⟩, step55107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16047 : Forces 14 118 10 [1,3,0,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29816⟩, step29817⟩, True.intro⟩, step29818⟩, True.intro⟩, step29819⟩, True.intro⟩, step29820⟩, step29821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7781 : Forces 14 118 9 [1,3,0,0,6,0,8,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16047
  decide +kernel

theorem step29822 : Forces 14 118 11 [1,3,0,0,6,0,0,8,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step29823 : Forces 14 118 11 [1,3,10,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step29824 : Forces 14 118 11 [1,3,0,10,6,0,0,8,5,0,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x6db35491aa4154c9314418834618830c2),(2,p 0x6db354916a4154c9314398834518828c2),(1,p 0x6db354916a4154c8314398834518828c2),(2,p 0x1b54a52499a318a24318818c2)] ?_
  decide +kernel

theorem step29825 : Forces 14 118 11 [1,3,0,0,6,10,0,8,5,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x1b54a52498e730b1c318818c2)] ?_
  decide +kernel

theorem step29826 : Forces 14 118 11 [1,3,0,0,6,0,10,8,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step29827 : Forces 14 118 11 [1,3,0,0,6,0,0,8,5,10,0,7,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step55108 : Forces 14 118 12 [1,3,0,0,6,0,0,8,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step55109 : Forces 14 118 12 [1,3,11,0,6,0,0,8,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step55110 : Forces 14 118 12 [1,3,0,11,6,0,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step55111 : Forces 14 118 12 [1,3,0,0,6,11,0,8,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step55112 : Forces 14 118 12 [1,3,0,0,6,0,11,8,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55113 : Forces 14 118 12 [1,3,0,0,6,0,0,8,5,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29828 : Forces 14 118 11 [1,3,0,0,6,0,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55109⟩, step55110⟩, True.intro⟩, step55111⟩, step55112⟩, True.intro⟩, True.intro⟩, step55113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16048 : Forces 14 118 10 [1,3,0,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29823⟩, step29824⟩, True.intro⟩, step29825⟩, step29826⟩, True.intro⟩, True.intro⟩, step29827⟩, step29828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7782 : Forces 14 118 9 [1,3,0,0,6,0,0,8,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16048
  decide +kernel

theorem step7783 : Forces 14 118 9 [1,3,0,0,6,0,0,0,5,8,0,7,2] [] Required := by
  refine priced 5001 [(38,p 0xd9ab50d5a4daea94628f34618830c2),(332,p 0xd9ab50d5a4baa990628f34518828c2),(95,p 0xd9ab50d5a4baa990628d2c518828c2),(57,p 0x192d6a2279e318a1c318818c2),(66,p 0xb5ac89e318c1c318818c2),(114,p 0x1e318c)] ?_
  decide +kernel

theorem step29829 : Forces 14 118 11 [1,3,0,0,6,0,0,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step29830 : Forces 14 118 11 [1,3,10,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine priced 10003 [(667,p 0x366a9255344731468a41852082902),(2000,p 0x52944cf3463142108),(2000,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step55114 : Forces 14 118 12 [1,3,0,10,6,0,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step55115 : Forces 14 118 12 [1,3,11,10,6,0,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step55116 : Forces 14 118 12 [1,3,0,10,6,11,0,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step95188 : Forces 14 118 13 [1,3,0,10,6,0,11,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95189 : Forces 14 118 13 [1,3,12,10,6,0,11,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95190 : Forces 14 118 13 [1,3,0,10,6,12,11,0,5,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b928389418420a34518828c2)] ?_
  decide +kernel

theorem step95191 : Forces 14 118 13 [1,3,0,10,6,0,11,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95192 : Forces 14 118 13 [1,3,0,10,6,0,11,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55117 : Forces 14 118 12 [1,3,0,10,6,0,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95189⟩, True.intro⟩, True.intro⟩, step95190⟩, True.intro⟩, step95191⟩, True.intro⟩, step95192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55118 : Forces 14 118 12 [1,3,0,10,6,0,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step55119 : Forces 14 118 12 [1,3,0,10,6,0,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step29831 : Forces 14 118 11 [1,3,0,10,6,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55115⟩, True.intro⟩, True.intro⟩, step55116⟩, step55117⟩, step55118⟩, True.intro⟩, step55119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55120 : Forces 14 118 12 [1,3,0,0,6,10,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step55121 : Forces 14 118 12 [1,3,11,0,6,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step55122 : Forces 14 118 12 [1,3,0,11,6,10,0,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95193 : Forces 14 118 13 [1,3,0,0,6,10,11,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95194 : Forces 14 118 13 [1,3,12,0,6,10,11,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95195 : Forces 14 118 13 [1,3,0,12,6,10,11,0,5,0,8,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd524b9483894184a0a34618830c2),(454,p 0x6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step95196 : Forces 14 118 13 [1,3,0,0,6,10,11,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95197 : Forces 14 118 13 [1,3,0,0,6,10,11,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55123 : Forces 14 118 12 [1,3,0,0,6,10,11,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95194⟩, step95195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95196⟩, True.intro⟩, step95197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55124 : Forces 14 118 12 [1,3,0,0,6,10,0,11,5,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55125 : Forces 14 118 12 [1,3,0,0,6,10,0,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step29832 : Forces 14 118 11 [1,3,0,0,6,10,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55121⟩, step55122⟩, True.intro⟩, True.intro⟩, step55123⟩, step55124⟩, True.intro⟩, step55125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55126 : Forces 14 118 12 [1,3,0,0,6,0,10,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55127 : Forces 14 118 12 [1,3,11,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step55128 : Forces 14 118 12 [1,3,0,11,6,0,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step55129 : Forces 14 118 12 [1,3,0,0,6,11,10,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step95198 : Forces 14 118 13 [1,3,0,0,6,0,10,11,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step95199 : Forces 14 118 13 [1,3,12,0,6,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137434 : Forces 14 118 14 [1,3,0,12,6,0,10,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137435 : Forces 14 118 14 [1,3,13,12,6,0,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163521 : Forces 14 118 15 [1,3,0,12,6,13,10,11,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163522 : Forces 14 118 15 [1,3,14,12,6,13,10,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163523 : Forces 14 118 15 [1,3,0,12,6,13,10,11,5,14,8,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step137436 : Forces 14 118 14 [1,3,0,12,6,13,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137437 : Forces 14 118 14 [1,3,0,12,6,0,10,11,5,13,8,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step95200 : Forces 14 118 13 [1,3,0,12,6,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137435⟩, True.intro⟩, True.intro⟩, step137436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137438 : Forces 14 118 14 [1,3,0,0,6,12,10,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137439 : Forces 14 118 14 [1,3,13,0,6,12,10,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137440 : Forces 14 118 14 [1,3,0,13,6,12,10,11,5,0,8,7,2] [] Required := by
  refine priced 5002 [(435,p 0xd9aa48b520528e34518828c2),(217,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step137441 : Forces 14 118 14 [1,3,0,0,6,12,10,11,5,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step95201 : Forces 14 118 13 [1,3,0,0,6,12,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137439⟩, step137440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95202 : Forces 14 118 13 [1,3,0,0,6,0,10,11,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55130 : Forces 14 118 12 [1,3,0,0,6,0,10,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95199⟩, step95200⟩, True.intro⟩, step95201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55131 : Forces 14 118 12 [1,3,0,0,6,0,10,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step29833 : Forces 14 118 11 [1,3,0,0,6,0,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55127⟩, step55128⟩, True.intro⟩, step55129⟩, True.intro⟩, step55130⟩, True.intro⟩, step55131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29834 : Forces 14 118 11 [1,3,0,0,6,0,0,10,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29835 : Forces 14 118 11 [1,3,0,0,6,0,0,0,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16049 : Forces 14 118 10 [1,3,0,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step29829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29830⟩, step29831⟩, True.intro⟩, step29832⟩, step29833⟩, step29834⟩, True.intro⟩, step29835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7784 : Forces 14 118 9 [1,3,0,0,6,0,0,0,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step16049
  decide +kernel

theorem step3308 : Forces 14 118 8 [1,3,0,0,6,0,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step7777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7778⟩, step7779⟩, True.intro⟩, step7780⟩, step7781⟩, step7782⟩, True.intro⟩, step7783⟩, step7784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3309 : Forces 14 118 8 [1,3,0,0,0,6,0,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa49cc44f34518828c2),(2,p 0x6db6ca524aa641cc3cd24418820c2),(2,p 0x1b6ca5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3310 : Forces 14 118 8 [1,3,7,0,0,6,0,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(497,p 0x36db66a925d528e62678c41862083102),(31,p 0x36db65a9255324e61e58841842082102),(590,p 0x36dae52924d11ce61a48841842082102),(714,p 0x36daa52924cf1ce61a2108),(311,p 0x36baa52924cf1ce6162108)] ?_
  decide +kernel

end Pure14L118
