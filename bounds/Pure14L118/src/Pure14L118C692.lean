import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19231 : Forces 14 118 10 [1,4,0,0,7,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step36265 : Forces 14 118 11 [1,4,9,0,7,0,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step36266 : Forces 14 118 11 [1,4,9,10,7,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step36267 : Forces 14 118 11 [1,4,9,0,7,10,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step68753 : Forces 14 118 12 [1,4,9,0,7,0,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68754 : Forces 14 118 12 [1,4,9,11,7,0,10,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step115143 : Forces 14 118 13 [1,4,9,0,7,11,10,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115144 : Forces 14 118 13 [1,4,9,12,7,11,10,0,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step115145 : Forces 14 118 13 [1,4,9,0,7,11,10,12,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x6db354916a40a51c78c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step115146 : Forces 14 118 13 [1,4,9,0,7,11,10,0,3,12,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab497290712830941478c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step115147 : Forces 14 118 13 [1,4,9,0,7,11,10,0,3,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step68755 : Forces 14 118 12 [1,4,9,0,7,11,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115145⟩, True.intro⟩, step115146⟩, step115147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68756 : Forces 14 118 12 [1,4,9,0,7,0,10,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68757 : Forces 14 118 12 [1,4,9,0,7,0,10,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step115148 : Forces 14 118 13 [1,4,9,0,7,0,10,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115149 : Forces 14 118 13 [1,4,9,12,7,0,10,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step115150 : Forces 14 118 13 [1,4,9,0,7,12,10,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step115151 : Forces 14 118 13 [1,4,9,0,7,0,10,12,3,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step115152 : Forces 14 118 13 [1,4,9,0,7,0,10,0,3,12,11,6,2] [] Required := by
  refine priced 10001 [(517,p 0x2e520e4c831478c41852082902),(62,p 0x2a4a0e44831478a41852082902),(27,p 0x2a4a0e44731468a41852082902),(418,p 0x2a4a0e44731468841842082102),(27,p 0x264a0e3c731468841842082102),(10,p 0x26420e3c63143108),(99,p 0x26420e3c63142908),(275,p 0x26420e3c63142108),(89,p 0x26420e3463142108),(10,p 0x89083863182108),(179,p 0x1084063182108)] ?_
  decide +kernel

theorem step68758 : Forces 14 118 12 [1,4,9,0,7,0,10,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115149⟩, True.intro⟩, step115150⟩, True.intro⟩, step115151⟩, True.intro⟩, step115152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36268 : Forces 14 118 11 [1,4,9,0,7,0,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68754⟩, True.intro⟩, step68755⟩, True.intro⟩, step68756⟩, True.intro⟩, step68757⟩, step68758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36269 : Forces 14 118 11 [1,4,9,0,7,0,0,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step36270 : Forces 14 118 11 [1,4,9,0,7,0,0,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36271 : Forces 14 118 11 [1,4,9,0,7,0,0,0,3,0,10,6,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x52944cf3463142108)] ?_
  decide +kernel

theorem step19232 : Forces 14 118 10 [1,4,9,0,7,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36266⟩, True.intro⟩, step36267⟩, step36268⟩, step36269⟩, True.intro⟩, step36270⟩, step36271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19233 : Forces 14 118 10 [1,4,0,9,7,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(268,p 0xdb66a925d54c9314398834618830c2),(625,p 0xdb66a925d54c8314398834518828c2),(89,p 0x6d529492699e318a24418820c2),(447,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step36272 : Forces 14 118 11 [1,4,0,0,7,9,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step36273 : Forces 14 118 11 [1,4,10,0,7,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step36274 : Forces 14 118 11 [1,4,0,10,7,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step68759 : Forces 14 118 12 [1,4,0,0,7,9,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step68760 : Forces 14 118 12 [1,4,11,0,7,9,10,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step68761 : Forces 14 118 12 [1,4,0,11,7,9,10,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step68762 : Forces 14 118 12 [1,4,0,0,7,9,10,11,3,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step68763 : Forces 14 118 12 [1,4,0,0,7,9,10,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(370,p 0x366ad435692e520e250612828f34518828c2),(186,p 0x366ad435692e520e250610828f34518828c2),(370,p 0x366ad435692e520e250610828f2c518828c2),(185,p 0x1b2d6a1284091c318818c2)] ?_
  decide +kernel

theorem step68764 : Forces 14 118 12 [1,4,0,0,7,9,10,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36275 : Forces 14 118 11 [1,4,0,0,7,9,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68760⟩, step68761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68762⟩, True.intro⟩, step68763⟩, step68764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36276 : Forces 14 118 11 [1,4,0,0,7,9,0,10,3,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x1b54a52498e730b1c318818c2)] ?_
  decide +kernel

theorem step36277 : Forces 14 118 11 [1,4,0,0,7,9,0,0,3,10,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x6cd5a86ad26d528e612728f34618830c2),(625,p 0x6cd5a86ad25d524e610728f34518828c2),(417,p 0x356b2678e73091c318818c2)] ?_
  decide +kernel

theorem step36278 : Forces 14 118 11 [1,4,0,0,7,9,0,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step19234 : Forces 14 118 10 [1,4,0,0,7,9,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36273⟩, step36274⟩, True.intro⟩, True.intro⟩, step36275⟩, step36276⟩, True.intro⟩, step36277⟩, step36278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36279 : Forces 14 118 11 [1,4,0,0,7,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68765 : Forces 14 118 12 [1,4,10,0,7,0,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68766 : Forces 14 118 12 [1,4,10,11,7,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step115153 : Forces 14 118 13 [1,4,10,0,7,11,9,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115154 : Forces 14 118 13 [1,4,10,12,7,11,9,0,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step115155 : Forces 14 118 13 [1,4,10,0,7,11,9,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115156 : Forces 14 118 13 [1,4,10,0,7,11,9,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115157 : Forces 14 118 13 [1,4,10,0,7,11,9,0,3,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step68767 : Forces 14 118 12 [1,4,10,0,7,11,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115155⟩, True.intro⟩, step115156⟩, step115157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68768 : Forces 14 118 12 [1,4,10,0,7,0,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68769 : Forces 14 118 12 [1,4,10,0,7,0,9,0,3,11,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step115158 : Forces 14 118 13 [1,4,10,0,7,0,9,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115159 : Forces 14 118 13 [1,4,10,12,7,0,9,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step115160 : Forces 14 118 13 [1,4,10,0,7,12,9,0,3,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step115161 : Forces 14 118 13 [1,4,10,0,7,0,9,12,3,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step115162 : Forces 14 118 13 [1,4,10,0,7,0,9,0,3,12,11,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step68770 : Forces 14 118 12 [1,4,10,0,7,0,9,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115159⟩, True.intro⟩, step115160⟩, True.intro⟩, step115161⟩, True.intro⟩, step115162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36280 : Forces 14 118 11 [1,4,10,0,7,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68766⟩, True.intro⟩, step68767⟩, True.intro⟩, step68768⟩, True.intro⟩, step68769⟩, step68770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36281 : Forces 14 118 11 [1,4,0,10,7,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(536,p 0x6db35492e520e4c9314398834518828c2),(178,p 0x6db35492e520e4c8314398834518828c2),(179,p 0x6db35492a520e4c8314398834518828c2),(178,p 0x36a94a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step68771 : Forces 14 118 12 [1,4,0,0,7,10,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step115163 : Forces 14 118 13 [1,4,11,0,7,10,9,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115164 : Forces 14 118 13 [1,4,11,12,7,10,9,0,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step115165 : Forces 14 118 13 [1,4,11,0,7,10,9,12,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step115166 : Forces 14 118 13 [1,4,11,0,7,10,9,0,3,12,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115167 : Forces 14 118 13 [1,4,11,0,7,10,9,0,3,0,12,6,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa497290712830941478c41862083102),(1333,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step68772 : Forces 14 118 12 [1,4,11,0,7,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115165⟩, True.intro⟩, step115166⟩, step115167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68773 : Forces 14 118 12 [1,4,0,11,7,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step68774 : Forces 14 118 12 [1,4,0,0,7,10,9,11,3,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step68775 : Forces 14 118 12 [1,4,0,0,7,10,9,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(370,p 0x366ad435692e520e250612828f34518828c2),(186,p 0x366ad435692e520e250610828f34518828c2),(370,p 0x366ad435692e520e250610828f2c518828c2),(185,p 0x1b2d6a1284091c318818c2)] ?_
  decide +kernel

theorem step68776 : Forces 14 118 12 [1,4,0,0,7,10,9,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36282 : Forces 14 118 11 [1,4,0,0,7,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68772⟩, step68773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68774⟩, True.intro⟩, step68775⟩, step68776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36283 : Forces 14 118 11 [1,4,0,0,7,0,9,10,3,0,0,6,2] [] Required := by
  refine priced 9998 [(658,p 0x6db354916a40a51c992628f34518828c2),(131,p 0x6db354916a40a51c990628d2c518828c2),(132,p 0x1b54a52478c628b24318818c2),(395,p 0x1b54a52478c628b1c318818c2),(131,p 0x6d529490c630b1c318818c2),(132,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step36284 : Forces 14 118 11 [1,4,0,0,7,0,9,0,3,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step68777 : Forces 14 118 12 [1,4,0,0,7,0,9,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68778 : Forces 14 118 12 [1,4,11,0,7,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step68779 : Forces 14 118 12 [1,4,0,11,7,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step68780 : Forces 14 118 12 [1,4,0,0,7,11,9,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step68781 : Forces 14 118 12 [1,4,0,0,7,0,9,11,3,0,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b354916a40a51c992628f2c518828c2),(1,p 0x54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step68782 : Forces 14 118 12 [1,4,0,0,7,0,9,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36285 : Forces 14 118 11 [1,4,0,0,7,0,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68778⟩, step68779⟩, True.intro⟩, step68780⟩, True.intro⟩, step68781⟩, True.intro⟩, step68782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19235 : Forces 14 118 10 [1,4,0,0,7,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36280⟩, step36281⟩, True.intro⟩, step36282⟩, True.intro⟩, step36283⟩, True.intro⟩, step36284⟩, step36285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19236 : Forces 14 118 10 [1,4,0,0,7,0,0,9,3,0,0,6,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a9235482a992628f34618830c2),(345,p 0xdb66a9231482a992628f34518828c2),(344,p 0x6d529492678c628b24318818c2),(345,p 0x6d529492668c628b1c318818c2)] ?_
  decide +kernel

theorem step19237 : Forces 14 118 10 [1,4,0,0,7,0,0,0,3,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a4baa990628f34518828c2),(1,p 0xd9ab50d5a4baa990628d2c518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step36286 : Forces 14 118 11 [1,4,0,0,7,0,0,0,3,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step36287 : Forces 14 118 11 [1,4,10,0,7,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step36288 : Forces 14 118 11 [1,4,0,10,7,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step36289 : Forces 14 118 11 [1,4,0,0,7,10,0,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step68783 : Forces 14 118 12 [1,4,0,0,7,0,10,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68784 : Forces 14 118 12 [1,4,11,0,7,0,10,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115168 : Forces 14 118 13 [1,4,0,11,7,0,10,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115169 : Forces 14 118 13 [1,4,12,11,7,0,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step115170 : Forces 14 118 13 [1,4,0,11,7,12,10,0,3,0,9,6,2] [] Required := by
  refine priced 9998 [(635,p 0x6cd524b9483894184a0a34518828c2),(317,p 0x6cd524a928389418420a34518828c2),(159,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step115171 : Forces 14 118 13 [1,4,0,11,7,0,10,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115172 : Forces 14 118 13 [1,4,0,11,7,0,10,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68785 : Forces 14 118 12 [1,4,0,11,7,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115169⟩, True.intro⟩, True.intro⟩, step115170⟩, True.intro⟩, step115171⟩, True.intro⟩, step115172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115173 : Forces 14 118 13 [1,4,0,0,7,11,10,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115174 : Forces 14 118 13 [1,4,12,0,7,11,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step115175 : Forces 14 118 13 [1,4,0,12,7,11,10,0,3,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step115176 : Forces 14 118 13 [1,4,0,0,7,11,10,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115177 : Forces 14 118 13 [1,4,0,0,7,11,10,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68786 : Forces 14 118 12 [1,4,0,0,7,11,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115174⟩, step115175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115176⟩, True.intro⟩, step115177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115178 : Forces 14 118 13 [1,4,0,0,7,0,10,11,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step115179 : Forces 14 118 13 [1,4,12,0,7,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151329 : Forces 14 118 14 [1,4,0,12,7,0,10,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step151330 : Forces 14 118 14 [1,4,13,12,7,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151331 : Forces 14 118 14 [1,4,0,12,7,13,10,11,3,0,9,6,2] [] Required := by
  refine priced 5002 [(435,p 0xd9aa48b520528e34518828c2),(217,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step151332 : Forces 14 118 14 [1,4,0,12,7,0,10,11,3,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step115180 : Forces 14 118 13 [1,4,0,12,7,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151330⟩, True.intro⟩, True.intro⟩, step151331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115181 : Forces 14 118 13 [1,4,0,0,7,12,10,11,3,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x366a922d4814a38f34518828c2),(1,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step115182 : Forces 14 118 13 [1,4,0,0,7,0,10,11,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68787 : Forces 14 118 12 [1,4,0,0,7,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115179⟩, step115180⟩, True.intro⟩, step115181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68788 : Forces 14 118 12 [1,4,0,0,7,0,10,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36290 : Forces 14 118 11 [1,4,0,0,7,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68784⟩, step68785⟩, True.intro⟩, step68786⟩, True.intro⟩, step68787⟩, True.intro⟩, step68788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68789 : Forces 14 118 12 [1,4,0,0,7,0,0,10,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step68790 : Forces 14 118 12 [1,4,11,0,7,0,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115183 : Forces 14 118 13 [1,4,0,11,7,0,0,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step115184 : Forces 14 118 13 [1,4,12,11,7,0,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step115185 : Forces 14 118 13 [1,4,0,11,7,12,0,10,3,0,9,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step168818 : Forces 14 118 15 [1,4,0,11,7,0,12,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168819 : Forces 14 118 15 [1,4,14,11,7,0,12,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step168820 : Forces 14 118 15 [1,4,0,11,7,14,12,10,3,0,9,6,2] [] Required := by
  refine priced 5002 [(435,p 0xd9aa48b520528e34518828c2),(217,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step168821 : Forces 14 118 15 [1,4,0,11,7,0,12,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151333 : Forces 14 118 14 [1,4,0,11,7,0,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168819⟩, True.intro⟩, True.intro⟩, step168820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115186 : Forces 14 118 13 [1,4,0,11,7,0,12,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151333
  decide +kernel

theorem step115187 : Forces 14 118 13 [1,4,0,11,7,0,0,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68791 : Forces 14 118 12 [1,4,0,11,7,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115184⟩, True.intro⟩, True.intro⟩, step115185⟩, step115186⟩, True.intro⟩, True.intro⟩, step115187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68792 : Forces 14 118 12 [1,4,0,0,7,11,0,10,3,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa41524e612728f34618830c2),(666,p 0x54a52498e730b1c318818c2)] ?_
  decide +kernel

theorem step115188 : Forces 14 118 13 [1,4,0,0,7,0,11,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step115189 : Forces 14 118 13 [1,4,12,0,7,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168822 : Forces 14 118 15 [1,4,0,12,7,0,11,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168823 : Forces 14 118 15 [1,4,14,12,7,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step168824 : Forces 14 118 15 [1,4,0,12,7,14,11,10,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step168825 : Forces 14 118 15 [1,4,0,12,7,0,11,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151334 : Forces 14 118 14 [1,4,0,12,7,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168823⟩, True.intro⟩, True.intro⟩, step168824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115190 : Forces 14 118 13 [1,4,0,12,7,0,11,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151334
  decide +kernel

theorem step115191 : Forces 14 118 13 [1,4,0,0,7,12,11,10,3,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x366a922d4814a38f34518828c2),(1,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step115192 : Forces 14 118 13 [1,4,0,0,7,0,11,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68793 : Forces 14 118 12 [1,4,0,0,7,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115189⟩, step115190⟩, True.intro⟩, step115191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68794 : Forces 14 118 12 [1,4,0,0,7,0,0,10,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step36291 : Forces 14 118 11 [1,4,0,0,7,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68790⟩, step68791⟩, True.intro⟩, step68792⟩, step68793⟩, True.intro⟩, True.intro⟩, step68794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36292 : Forces 14 118 11 [1,4,0,0,7,0,0,0,3,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step19238 : Forces 14 118 10 [1,4,0,0,7,0,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step36286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36287⟩, step36288⟩, True.intro⟩, step36289⟩, step36290⟩, step36291⟩, True.intro⟩, step36292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10076 : Forces 14 118 9 [1,4,0,0,7,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step19231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19232⟩, step19233⟩, True.intro⟩, step19234⟩, step19235⟩, step19236⟩, True.intro⟩, step19237⟩, step19238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4286 : Forces 14 118 8 [1,4,0,0,7,0,0,0,3,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step10076
  decide +kernel

theorem step19239 : Forces 14 118 10 [1,4,0,0,0,7,0,0,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36293 : Forces 14 118 11 [1,4,9,0,0,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step36294 : Forces 14 118 11 [1,4,9,10,0,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730f1ca40c51852882942),(1,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step36295 : Forces 14 118 11 [1,4,9,0,10,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step68795 : Forces 14 118 12 [1,4,9,0,0,7,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step68796 : Forces 14 118 12 [1,4,9,11,0,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa495250712830f1ca40c51852882942),(953,p 0x36a94a49321071a2948),(476,p 0x36a94a489420314a),(1428,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step68797 : Forces 14 118 12 [1,4,9,0,11,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 10004 [(167,p 0x36d9aa497290714830941478e41862083102),(333,p 0x36d9aa497290714830941478c41862083102),(167,p 0x36d9aa495290712830941478c41862083102),(1166,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step68798 : Forces 14 118 12 [1,4,9,0,0,7,10,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68799 : Forces 14 118 12 [1,4,9,0,0,7,10,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step68800 : Forces 14 118 12 [1,4,9,0,0,7,10,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36296 : Forces 14 118 11 [1,4,9,0,0,7,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68796⟩, step68797⟩, True.intro⟩, True.intro⟩, step68798⟩, True.intro⟩, step68799⟩, step68800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36297 : Forces 14 118 11 [1,4,9,0,0,7,0,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step36298 : Forces 14 118 11 [1,4,9,0,0,7,0,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36299 : Forces 14 118 11 [1,4,9,0,0,7,0,0,3,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c73986922106)] ?_
  decide +kernel

theorem step19240 : Forces 14 118 10 [1,4,9,0,0,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36294⟩, step36295⟩, True.intro⟩, step36296⟩, step36297⟩, True.intro⟩, step36298⟩, step36299⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
