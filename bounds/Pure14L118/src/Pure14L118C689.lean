import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19215 : Forces 14 118 10 [1,4,7,0,0,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a278c41852082902),(2,p 0x1b6ca524aa689e68841842082102),(2,p 0x6ca5289a279a2108)] ?_
  decide +kernel

theorem step19216 : Forces 14 118 10 [1,4,7,9,0,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(196,p 0xdb66a925554d31ca40e51862883142),(502,p 0xdb66a925534cf18a40a51852882942),(391,p 0x36a94a4934cf3452902946),(531,p 0x6d529492679e294a),(391,p 0x65529492679e294a),(168,p 0x5d529492679a294a),(391,p 0x294a2679a294a),(167,p 0x294a1e318c)] ?_
  decide +kernel

theorem step36216 : Forces 14 118 11 [1,4,7,0,9,0,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step36217 : Forces 14 118 11 [1,4,7,10,9,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step36218 : Forces 14 118 11 [1,4,7,0,9,10,0,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x36a94a4933c73982108),(714,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step151221 : Forces 14 118 14 [1,4,7,0,9,0,10,0,3,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step151222 : Forces 14 118 14 [1,4,7,13,9,0,10,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step168756 : Forces 14 118 15 [1,4,7,0,9,13,10,0,3,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step168757 : Forces 14 118 15 [1,4,7,14,9,13,10,0,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step168758 : Forces 14 118 15 [1,4,7,0,9,13,10,14,3,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step168759 : Forces 14 118 15 [1,4,7,0,9,13,10,0,3,14,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838941868a41852082902),(1,p 0x16b5894202108)] ?_
  decide +kernel

theorem step168760 : Forces 14 118 15 [1,4,7,0,9,13,10,0,3,0,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step151223 : Forces 14 118 14 [1,4,7,0,9,13,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step168756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168758⟩, True.intro⟩, step168759⟩, step168760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151224 : Forces 14 118 14 [1,4,7,0,9,0,10,13,3,0,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa52923c631458841842082102),(1666,p 0x32a94a4863182108),(1667,p 0x1754a524318c)] ?_
  decide +kernel

theorem step151225 : Forces 14 118 14 [1,4,7,0,9,0,10,0,3,13,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x366ad435692e520e4c831478c41852082902),(323,p 0x366ad435692e520e4c731468a41852082902),(322,p 0x16b589420318c)] ?_
  decide +kernel

theorem step151226 : Forces 14 118 14 [1,4,7,0,9,0,10,0,3,0,13,6,2] [] Required := by
  refine priced 9998 [(588,p 0x1b35492a4a0e4c731468a41852082902),(588,p 0x152949264a0e3c631458841842082102),(1765,p 0x1529491284063182108)] ?_
  decide +kernel

theorem step115046 : Forces 14 118 13 [1,4,7,0,9,0,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step151221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151222⟩, True.intro⟩, step151223⟩, True.intro⟩, step151224⟩, True.intro⟩, step151225⟩, step151226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68673 : Forces 14 118 12 [1,4,7,0,9,0,10,0,3,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step115046
  decide +kernel

theorem step36219 : Forces 14 118 11 [1,4,7,0,9,0,10,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step68673
  decide +kernel

theorem step36220 : Forces 14 118 11 [1,4,7,0,9,0,0,10,3,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db354916a4154c831478c41852082902),(769,p 0xbaa52923c63182108),(770,p 0x5ad63c63182108),(769,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step36221 : Forces 14 118 11 [1,4,7,0,9,0,0,0,3,10,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a86ad25554c731468a41852082902),(556,p 0x99e318c)] ?_
  decide +kernel

theorem step36222 : Forces 14 118 11 [1,4,7,0,9,0,0,0,3,0,10,6,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x52944cf3463142108)] ?_
  decide +kernel

theorem step19217 : Forces 14 118 10 [1,4,7,0,9,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36217⟩, True.intro⟩, step36218⟩, step36219⟩, step36220⟩, True.intro⟩, step36221⟩, step36222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19218 : Forces 14 118 10 [1,4,7,0,0,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step36223 : Forces 14 118 11 [1,4,7,0,0,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step36224 : Forces 14 118 11 [1,4,7,10,0,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492a520e4cf1ca40c51862883142),(454,p 0x6db35492a4a0e44f18a40a51852882942),(1515,p 0xdaa52924c941c79a2948),(1061,p 0x318c)] ?_
  decide +kernel

theorem step151227 : Forces 14 118 14 [1,4,7,0,10,0,9,0,3,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step151228 : Forces 14 118 14 [1,4,7,13,10,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa499290726498a1cc40c61863083182),(382,p 0xdb66a925ca41c99262873103186),(76,p 0xdb66a9254941c98e62873103186),(229,p 0x6db35492a4a0e4c73143188),(153,p 0x6db31492a4a0e4c73143188),(382,p 0x36a94a49325071e318a),(76,p 0xdaa529225081e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step168761 : Forces 14 118 15 [1,4,7,0,10,13,9,0,3,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step168762 : Forces 14 118 15 [1,4,7,14,10,13,9,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step168763 : Forces 14 118 15 [1,4,7,0,10,13,9,14,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step168764 : Forces 14 118 15 [1,4,7,0,10,13,9,0,3,14,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838941868a41852082902),(1,p 0x16b5894202108)] ?_
  decide +kernel

theorem step168765 : Forces 14 118 15 [1,4,7,0,10,13,9,0,3,0,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step151229 : Forces 14 118 14 [1,4,7,0,10,13,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step168761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168763⟩, True.intro⟩, step168764⟩, step168765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151230 : Forces 14 118 14 [1,4,7,0,10,0,9,13,3,0,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa52923c631458841842082102),(1666,p 0x32a94a4863182108),(1667,p 0x1754a524318c)] ?_
  decide +kernel

theorem step151231 : Forces 14 118 14 [1,4,7,0,10,0,9,0,3,13,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e4c731468a41852082902),(1,p 0x2d6b1284063182108)] ?_
  decide +kernel

theorem step151232 : Forces 14 118 14 [1,4,7,0,10,0,9,0,3,0,13,6,2] [] Required := by
  refine priced 9998 [(588,p 0x1b35492a4a0e4c731468a41852082902),(588,p 0x152949264a0e3c631458841842082102),(1765,p 0x1529491284063182108)] ?_
  decide +kernel

theorem step115047 : Forces 14 118 13 [1,4,7,0,10,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step151227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151228⟩, True.intro⟩, step151229⟩, True.intro⟩, step151230⟩, True.intro⟩, step151231⟩, step151232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68674 : Forces 14 118 12 [1,4,7,0,10,0,9,0,3,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step115047
  decide +kernel

theorem step36225 : Forces 14 118 11 [1,4,7,0,10,0,9,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step68674
  decide +kernel

theorem step36226 : Forces 14 118 11 [1,4,7,0,0,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e25061e68a41852082902),(1,p 0x36a94a49325071a58841842082102),(2,p 0x36a94a4894206922106),(2,p 0xbaa52922508162108),(3,p 0x294a)] ?_
  decide +kernel

theorem step36227 : Forces 14 118 11 [1,4,7,0,0,0,9,10,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36b94a48a52079a58841842082102),(1,p 0x6d529491e5922106),(2,p 0x1754a5246962108),(1,p 0xb5ac6962108),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step36228 : Forces 14 118 11 [1,4,7,0,0,0,9,0,3,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad254a41c99e68a41852082902),(1,p 0x16b5894206962108)] ?_
  decide +kernel

theorem step36229 : Forces 14 118 11 [1,4,7,0,0,0,9,0,3,0,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(1666,p 0xa94a4894207962108)] ?_
  decide +kernel

theorem step19219 : Forces 14 118 10 [1,4,7,0,0,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36224⟩, step36225⟩, step36226⟩, True.intro⟩, step36227⟩, True.intro⟩, step36228⟩, step36229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19220 : Forces 14 118 10 [1,4,7,0,0,0,0,9,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step19221 : Forces 14 118 10 [1,4,7,0,0,0,0,0,3,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step19222 : Forces 14 118 10 [1,4,7,0,0,0,0,0,3,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52889e6962108)] ?_
  decide +kernel

theorem step10074 : Forces 14 118 9 [1,4,7,0,0,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step19215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19216⟩, step19217⟩, step19218⟩, step19219⟩, step19220⟩, True.intro⟩, step19221⟩, step19222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4284 : Forces 14 118 8 [1,4,7,0,0,0,0,0,3,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step10074
  decide +kernel

theorem step19223 : Forces 14 118 10 [1,4,0,7,0,0,0,0,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step19224 : Forces 14 118 10 [1,4,9,7,0,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(196,p 0xdb66a925554d31ca40e51862883142),(502,p 0xdb66a925534cf18a40a51852882942),(391,p 0x36a94a4934cf3452902946),(531,p 0x6d529492679e294a),(391,p 0x65529492679e294a),(168,p 0x5d529492679a294a),(391,p 0x294a2679a294a),(167,p 0x294a1e318c)] ?_
  decide +kernel

theorem step36230 : Forces 14 118 11 [1,4,0,7,9,0,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step36231 : Forces 14 118 11 [1,4,10,7,9,0,0,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step36232 : Forces 14 118 11 [1,4,0,7,9,10,0,0,3,0,0,6,2] [] Required := by
  refine priced 5001 [(95,p 0x6db35492ea92730939449c83c618830c2),(355,p 0x6db35492ea92730839439c834518828c2),(24,p 0x36a94a4934c739839ca2c518828c2)] ?_
  decide +kernel

theorem step36233 : Forces 14 118 11 [1,4,0,7,9,0,10,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(88,p 0x6db35492e520e4c9314418834618830c2),(351,p 0x6db35492e520e4c9314398834518828c2),(438,p 0x6db35492e520e4c8314398834518828c2),(176,p 0x36a94a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step36234 : Forces 14 118 11 [1,4,0,7,9,0,0,10,3,0,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0x6db354916a4154c9314398834518828c2),(435,p 0x6db354916a4154c8314398834518828c2),(217,p 0x36a94a4933c6314318824418820c2)] ?_
  decide +kernel

theorem step36235 : Forces 14 118 11 [1,4,0,7,9,0,0,0,3,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step36236 : Forces 14 118 11 [1,4,0,7,9,0,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step19225 : Forces 14 118 10 [1,4,0,7,9,0,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36231⟩, True.intro⟩, True.intro⟩, step36232⟩, step36233⟩, step36234⟩, True.intro⟩, step36235⟩, step36236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36237 : Forces 14 118 11 [1,4,0,7,0,9,0,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step36238 : Forces 14 118 11 [1,4,10,7,0,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730f1ca40c51852882942),(1,p 0xdaa52924d31ce61a2948)] ?_
  decide +kernel

theorem step36239 : Forces 14 118 11 [1,4,0,7,10,9,0,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step68675 : Forces 14 118 12 [1,4,0,7,0,9,10,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68676 : Forces 14 118 12 [1,4,11,7,0,9,10,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step68677 : Forces 14 118 12 [1,4,0,7,11,9,10,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step115048 : Forces 14 118 13 [1,4,0,7,0,9,10,11,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115049 : Forces 14 118 13 [1,4,12,7,0,9,10,11,3,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step115050 : Forces 14 118 13 [1,4,0,7,12,9,10,11,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step115051 : Forces 14 118 13 [1,4,0,7,0,9,10,11,3,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step151233 : Forces 14 118 14 [1,4,0,7,0,9,10,11,3,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151234 : Forces 14 118 14 [1,4,13,7,0,9,10,11,3,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step151235 : Forces 14 118 14 [1,4,0,7,13,9,10,11,3,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step151236 : Forces 14 118 14 [1,4,0,7,0,9,10,11,3,13,12,6,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step115052 : Forces 14 118 13 [1,4,0,7,0,9,10,11,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step151233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151234⟩, True.intro⟩, step151235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68678 : Forces 14 118 12 [1,4,0,7,0,9,10,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115049⟩, True.intro⟩, step115050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115051⟩, step115052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68679 : Forces 14 118 12 [1,4,0,7,0,9,10,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad435692e520e290622394834518828c2),(334,p 0x366ad435692e520e250622394834518828c2),(333,p 0x366ad435692e520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step68680 : Forces 14 118 12 [1,4,0,7,0,9,10,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36240 : Forces 14 118 11 [1,4,0,7,0,9,10,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68676⟩, True.intro⟩, step68677⟩, True.intro⟩, True.intro⟩, step68678⟩, True.intro⟩, step68679⟩, step68680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68681 : Forces 14 118 12 [1,4,0,7,0,9,0,10,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68682 : Forces 14 118 12 [1,4,11,7,0,9,0,10,3,0,0,6,2] [] Required := by
  refine priced 137 [(1,p 0x36d9aa48d520a94731320a40c51862883142),(4,p 0x36d9aa48d520a92731118a40c51862883142),(17,p 0x6d7294914a41320e61a3148),(3,p 0xd94a50739c314a)] ?_
  decide +kernel

theorem step68683 : Forces 14 118 12 [1,4,0,7,11,9,0,10,3,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step115053 : Forces 14 118 13 [1,4,0,7,0,9,11,10,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115054 : Forces 14 118 13 [1,4,12,7,0,9,11,10,3,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step115055 : Forces 14 118 13 [1,4,0,7,12,9,11,10,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step115056 : Forces 14 118 13 [1,4,0,7,0,9,11,10,3,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step115057 : Forces 14 118 13 [1,4,0,7,0,9,11,10,3,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step68684 : Forces 14 118 12 [1,4,0,7,0,9,11,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115054⟩, True.intro⟩, step115055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115056⟩, step115057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68685 : Forces 14 118 12 [1,4,0,7,0,9,0,10,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step115058 : Forces 14 118 13 [1,4,0,7,0,9,0,10,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115059 : Forces 14 118 13 [1,4,12,7,0,9,0,10,3,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step115060 : Forces 14 118 13 [1,4,0,7,12,9,0,10,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step168766 : Forces 14 118 15 [1,4,0,7,0,9,12,10,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168767 : Forces 14 118 15 [1,4,14,7,0,9,12,10,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168768 : Forces 14 118 15 [1,4,0,7,14,9,12,10,3,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step168769 : Forces 14 118 15 [1,4,0,7,0,9,12,10,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151237 : Forces 14 118 14 [1,4,0,7,0,9,12,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168767⟩, True.intro⟩, step168768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115061 : Forces 14 118 13 [1,4,0,7,0,9,12,10,3,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step151237
  decide +kernel

theorem step115062 : Forces 14 118 13 [1,4,0,7,0,9,0,10,3,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68686 : Forces 14 118 12 [1,4,0,7,0,9,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115059⟩, True.intro⟩, step115060⟩, True.intro⟩, step115061⟩, True.intro⟩, True.intro⟩, step115062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36241 : Forces 14 118 11 [1,4,0,7,0,9,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68682⟩, True.intro⟩, step68683⟩, True.intro⟩, step68684⟩, True.intro⟩, True.intro⟩, step68685⟩, step68686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36242 : Forces 14 118 11 [1,4,0,7,0,9,0,0,3,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step68687 : Forces 14 118 12 [1,4,0,7,0,9,0,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68688 : Forces 14 118 12 [1,4,11,7,0,9,0,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step68689 : Forces 14 118 12 [1,4,0,7,11,9,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step115063 : Forces 14 118 13 [1,4,0,7,0,9,11,0,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115064 : Forces 14 118 13 [1,4,12,7,0,9,11,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step151238 : Forces 14 118 14 [1,4,0,7,12,9,11,0,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151239 : Forces 14 118 14 [1,4,13,7,12,9,11,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151240 : Forces 14 118 14 [1,4,0,7,12,9,11,13,3,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step151241 : Forces 14 118 14 [1,4,0,7,12,9,11,0,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115065 : Forces 14 118 13 [1,4,0,7,12,9,11,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151240⟩, True.intro⟩, step151241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151242 : Forces 14 118 14 [1,4,0,7,0,9,11,12,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151243 : Forces 14 118 14 [1,4,13,7,0,9,11,12,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151244 : Forces 14 118 14 [1,4,0,7,13,9,11,12,3,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step151245 : Forces 14 118 14 [1,4,0,7,0,9,11,12,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115066 : Forces 14 118 13 [1,4,0,7,0,9,11,12,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151243⟩, True.intro⟩, step151244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115067 : Forces 14 118 13 [1,4,0,7,0,9,11,0,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68690 : Forces 14 118 12 [1,4,0,7,0,9,11,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115064⟩, True.intro⟩, step115065⟩, True.intro⟩, True.intro⟩, step115066⟩, True.intro⟩, step115067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115068 : Forces 14 118 13 [1,4,0,7,0,9,0,11,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115069 : Forces 14 118 13 [1,4,12,7,0,9,0,11,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step115070 : Forces 14 118 13 [1,4,0,7,12,9,0,11,3,0,10,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step151246 : Forces 14 118 14 [1,4,0,7,0,9,12,11,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151247 : Forces 14 118 14 [1,4,13,7,0,9,12,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177895 : Forces 14 118 16 [1,4,0,7,13,9,12,11,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177896 : Forces 14 118 16 [1,4,15,7,13,9,12,11,3,0,10,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step177897 : Forces 14 118 16 [1,4,0,7,13,9,12,11,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168770 : Forces 14 118 15 [1,4,0,7,13,9,12,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151248 : Forces 14 118 14 [1,4,0,7,13,9,12,11,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step168770
  decide +kernel

theorem step151249 : Forces 14 118 14 [1,4,0,7,0,9,12,11,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115071 : Forces 14 118 13 [1,4,0,7,0,9,12,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151247⟩, True.intro⟩, step151248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115072 : Forces 14 118 13 [1,4,0,7,0,9,0,11,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68691 : Forces 14 118 12 [1,4,0,7,0,9,0,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115069⟩, True.intro⟩, step115070⟩, True.intro⟩, step115071⟩, True.intro⟩, True.intro⟩, step115072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68692 : Forces 14 118 12 [1,4,0,7,0,9,0,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36243 : Forces 14 118 11 [1,4,0,7,0,9,0,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68688⟩, True.intro⟩, step68689⟩, True.intro⟩, step68690⟩, step68691⟩, True.intro⟩, step68692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19226 : Forces 14 118 10 [1,4,0,7,0,9,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36238⟩, True.intro⟩, step36239⟩, True.intro⟩, step36240⟩, step36241⟩, True.intro⟩, step36242⟩, step36243⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
