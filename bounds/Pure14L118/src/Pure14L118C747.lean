import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10654 : Forces 14 118 9 [1,0,4,0,0,0,6,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37282 : Forces 14 118 11 [1,8,4,0,0,0,6,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step37283 : Forces 14 118 11 [1,8,4,10,0,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step70212 : Forces 14 118 12 [1,8,4,0,10,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70213 : Forces 14 118 12 [1,8,4,11,10,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70214 : Forces 14 118 12 [1,8,4,0,10,11,6,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106),(667,p 0x5294)] ?_
  decide +kernel

theorem step70215 : Forces 14 118 12 [1,8,4,0,10,0,6,11,7,0,0,3,2] [] Required := by
  refine priced 10001 [(769,p 0x36d9aa48a520528e4c831468a41852082902),(257,p 0xdaa529244731458a41842082102),(769,p 0x36a94a48f18c5122106),(256,p 0xa528318c)] ?_
  decide +kernel

theorem step70216 : Forces 14 118 12 [1,8,4,0,10,0,6,0,7,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c731468a41852082902),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step70217 : Forces 14 118 12 [1,8,4,0,10,0,6,0,7,0,11,3,2] [] Required := by
  refine priced 9998 [(333,p 0x1b35492a4a0e44731458a41852082902),(667,p 0x172949264a0e3c731458a41852082902),(333,p 0x172949264a0e3c731458a41842082102),(4000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step37284 : Forces 14 118 11 [1,8,4,0,10,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70213⟩, True.intro⟩, step70214⟩, True.intro⟩, step70215⟩, True.intro⟩, step70216⟩, step70217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70218 : Forces 14 118 12 [1,8,4,0,0,10,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step70219 : Forces 14 118 12 [1,8,4,11,0,10,6,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa495250712830f1ca40c51852882942),(953,p 0x36a94a49321071a2948),(476,p 0x36a94a489420314a),(1428,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step70220 : Forces 14 118 12 [1,8,4,0,11,10,6,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106),(667,p 0x5294)] ?_
  decide +kernel

theorem step70221 : Forces 14 118 12 [1,8,4,0,0,10,6,11,7,0,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48d520528e29462688e41862083102),(334,p 0xdaa529229481e58841842082102),(1666,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step169278 : Forces 14 118 15 [1,8,4,0,0,10,6,0,7,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step169279 : Forces 14 118 15 [1,8,4,14,0,10,6,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step178336 : Forces 14 118 16 [1,8,4,0,14,10,6,0,7,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step178337 : Forces 14 118 16 [1,8,4,15,14,10,6,0,7,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step178338 : Forces 14 118 16 [1,8,4,0,14,10,6,15,7,11,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x356b122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step178339 : Forces 14 118 16 [1,8,4,0,14,10,6,0,7,11,15,3,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step169280 : Forces 14 118 15 [1,8,4,0,14,10,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step178336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178338⟩, True.intro⟩, True.intro⟩, step178339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169281 : Forces 14 118 15 [1,8,4,0,0,10,6,14,7,11,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xd5ac5922106),(1,p 0xb5ac5922106)] ?_
  decide +kernel

theorem step169282 : Forces 14 118 15 [1,8,4,0,0,10,6,0,7,11,14,3,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step151952 : Forces 14 118 14 [1,8,4,0,0,10,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step169278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169279⟩, step169280⟩, True.intro⟩, True.intro⟩, step169281⟩, True.intro⟩, True.intro⟩, step169282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116673 : Forces 14 118 13 [1,8,4,0,0,10,6,0,7,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151952
  decide +kernel

theorem step70222 : Forces 14 118 12 [1,8,4,0,0,10,6,0,7,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116673
  decide +kernel

theorem step70223 : Forces 14 118 12 [1,8,4,0,0,10,6,0,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step37285 : Forces 14 118 11 [1,8,4,0,0,10,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70219⟩, step70220⟩, True.intro⟩, True.intro⟩, step70221⟩, True.intro⟩, step70222⟩, step70223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37286 : Forces 14 118 11 [1,8,4,0,0,0,6,10,7,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x65529491e5922106)] ?_
  decide +kernel

theorem step70224 : Forces 14 118 12 [1,8,4,0,0,0,6,0,7,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step70225 : Forces 14 118 12 [1,8,4,11,0,0,6,0,7,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435692e520e4d11ca40c51852882942),(1,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step70226 : Forces 14 118 12 [1,8,4,0,11,0,6,0,7,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c731468a41852082902),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step70227 : Forces 14 118 12 [1,8,4,0,0,11,6,0,7,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step70228 : Forces 14 118 12 [1,8,4,0,0,0,6,11,7,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step70229 : Forces 14 118 12 [1,8,4,0,0,0,6,0,7,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step37287 : Forces 14 118 11 [1,8,4,0,0,0,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step70224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70225⟩, step70226⟩, step70227⟩, True.intro⟩, step70228⟩, True.intro⟩, True.intro⟩, step70229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37288 : Forces 14 118 11 [1,8,4,0,0,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20067 : Forces 14 118 10 [1,8,4,0,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step37282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37283⟩, step37284⟩, step37285⟩, True.intro⟩, step37286⟩, True.intro⟩, step37287⟩, step37288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10655 : Forces 14 118 9 [1,8,4,0,0,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20067
  decide +kernel

theorem step10656 : Forces 14 118 9 [1,0,4,8,0,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step20068 : Forces 14 118 10 [1,0,4,0,8,0,6,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70230 : Forces 14 118 12 [1,9,4,0,8,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70231 : Forces 14 118 12 [1,9,4,11,8,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70232 : Forces 14 118 12 [1,9,4,0,8,11,6,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106),(667,p 0x5294)] ?_
  decide +kernel

theorem step70233 : Forces 14 118 12 [1,9,4,0,8,0,6,11,7,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9aa48a520528e4c931468c41852082902),(416,p 0x36d9aa48a520528e4c831468a41852082902),(417,p 0x36a94a48f18c5162106),(417,p 0x36a94a48f18c5122106)] ?_
  decide +kernel

theorem step116674 : Forces 14 118 13 [1,9,4,0,8,0,6,0,7,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116675 : Forces 14 118 13 [1,9,4,12,8,0,6,0,7,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step116676 : Forces 14 118 13 [1,9,4,0,8,12,6,0,7,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116677 : Forces 14 118 13 [1,9,4,0,8,0,6,12,7,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step116678 : Forces 14 118 13 [1,9,4,0,8,0,6,0,7,11,12,3,2] [] Required := by
  refine priced 5000 [(769,p 0x264a0e44731458a41842082102),(385,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70234 : Forces 14 118 12 [1,9,4,0,8,0,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step116674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116675⟩, True.intro⟩, step116676⟩, True.intro⟩, step116677⟩, True.intro⟩, True.intro⟩, step116678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70235 : Forces 14 118 12 [1,9,4,0,8,0,6,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37289 : Forces 14 118 11 [1,9,4,0,8,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step70230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70231⟩, True.intro⟩, step70232⟩, True.intro⟩, step70233⟩, True.intro⟩, step70234⟩, step70235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20069 : Forces 14 118 10 [1,9,4,0,8,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37289
  decide +kernel

theorem step20070 : Forces 14 118 10 [1,0,4,9,8,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20071 : Forces 14 118 10 [1,0,4,0,8,9,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step20072 : Forces 14 118 10 [1,0,4,0,8,0,6,9,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20073 : Forces 14 118 10 [1,0,4,0,8,0,6,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20074 : Forces 14 118 10 [1,0,4,0,8,0,6,0,7,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10657 : Forces 14 118 9 [1,0,4,0,8,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20069⟩, True.intro⟩, step20070⟩, True.intro⟩, step20071⟩, True.intro⟩, step20072⟩, True.intro⟩, step20073⟩, step20074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20075 : Forces 14 118 10 [1,0,4,0,0,8,6,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20076 : Forces 14 118 10 [1,9,4,0,0,8,6,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step20077 : Forces 14 118 10 [1,0,4,9,0,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step20078 : Forces 14 118 10 [1,0,4,0,9,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step20079 : Forces 14 118 10 [1,0,4,0,0,8,6,9,7,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20080 : Forces 14 118 10 [1,0,4,0,0,8,6,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20081 : Forces 14 118 10 [1,0,4,0,0,8,6,0,7,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step10658 : Forces 14 118 9 [1,0,4,0,0,8,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20076⟩, True.intro⟩, step20077⟩, step20078⟩, True.intro⟩, True.intro⟩, step20079⟩, True.intro⟩, step20080⟩, step20081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10659 : Forces 14 118 9 [1,0,4,0,0,0,6,8,7,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step10660 : Forces 14 118 9 [1,0,4,0,0,0,6,0,7,8,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0xd9ab50d5a4b94839344f1883162882),(257,p 0xd9ab50d5a4a9483933cb1483122082),(256,p 0x10840f14a50e1882),(256,p 0x18c60a1082)] ?_
  decide +kernel

theorem step10661 : Forces 14 118 9 [1,0,4,0,0,0,6,0,7,0,8,3,2] [] Required := by
  refine priced 10003 [(455,p 0x6cd524b94839344f1883162882),(454,p 0x6cc52499283913cb1483122082),(455,p 0x5ca524992838f3cb10830e1882),(454,p 0xa528990838f34910830e1882)] ?_
  decide +kernel

theorem step4569 : Forces 14 118 8 [1,0,4,0,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10655⟩, True.intro⟩, step10656⟩, step10657⟩, step10658⟩, True.intro⟩, step10659⟩, True.intro⟩, step10660⟩, step10661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10662 : Forces 14 118 9 [1,0,4,0,0,0,6,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10663 : Forces 14 118 9 [1,8,4,0,0,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51554941c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step10664 : Forces 14 118 9 [1,0,4,8,0,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c99e394818a3162882),(666,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step20082 : Forces 14 118 10 [1,0,4,0,8,0,6,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70236 : Forces 14 118 12 [1,9,4,0,8,0,6,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70237 : Forces 14 118 12 [1,9,4,11,8,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116679 : Forces 14 118 13 [1,9,4,0,8,11,6,0,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116680 : Forces 14 118 13 [1,9,4,12,8,11,6,0,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step178340 : Forces 14 118 16 [1,9,4,0,8,11,6,12,0,7,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178341 : Forces 14 118 16 [1,9,4,15,8,11,6,12,0,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step183688 : Forces 14 118 17 [1,9,4,0,8,11,6,12,15,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183689 : Forces 14 118 17 [1,9,4,16,8,11,6,12,15,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step183690 : Forces 14 118 17 [1,9,4,0,8,11,6,12,15,7,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step178342 : Forces 14 118 16 [1,9,4,0,8,11,6,12,15,7,0,3,2] [] Required := by
  refine splitGap ?_ step183688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178343 : Forces 14 118 16 [1,9,4,0,8,11,6,12,0,7,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step169283 : Forces 14 118 15 [1,9,4,0,8,11,6,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step178340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178342⟩, True.intro⟩, step178343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151953 : Forces 14 118 14 [1,9,4,0,8,11,6,12,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169283
  decide +kernel

theorem step116681 : Forces 14 118 13 [1,9,4,0,8,11,6,12,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151953
  decide +kernel

theorem step116682 : Forces 14 118 13 [1,9,4,0,8,11,6,0,12,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116683 : Forces 14 118 13 [1,9,4,0,8,11,6,0,0,7,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70238 : Forces 14 118 12 [1,9,4,0,8,11,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step116679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116681⟩, step116682⟩, True.intro⟩, step116683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70239 : Forces 14 118 12 [1,9,4,0,8,0,6,11,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step116684 : Forces 14 118 13 [1,9,4,0,8,0,6,0,11,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116685 : Forces 14 118 13 [1,9,4,12,8,0,6,0,11,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step116686 : Forces 14 118 13 [1,9,4,0,8,12,6,0,11,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116687 : Forces 14 118 13 [1,9,4,0,8,0,6,12,11,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step116688 : Forces 14 118 13 [1,9,4,0,8,0,6,0,11,7,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70240 : Forces 14 118 12 [1,9,4,0,8,0,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step116684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116685⟩, True.intro⟩, step116686⟩, True.intro⟩, step116687⟩, True.intro⟩, True.intro⟩, step116688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70241 : Forces 14 118 12 [1,9,4,0,8,0,6,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37290 : Forces 14 118 11 [1,9,4,0,8,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step70236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70237⟩, True.intro⟩, step70238⟩, True.intro⟩, step70239⟩, step70240⟩, True.intro⟩, step70241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20083 : Forces 14 118 10 [1,9,4,0,8,0,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37290
  decide +kernel

theorem step20084 : Forces 14 118 10 [1,0,4,9,8,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37291 : Forces 14 118 11 [1,0,4,0,8,9,6,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37292 : Forces 14 118 11 [1,10,4,0,8,9,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step37293 : Forces 14 118 11 [1,0,4,10,8,9,6,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c2105162882),(2,p 0x6cd5a8aaa4a0e2106122082),(2,p 0x6ad64d321070e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37294 : Forces 14 118 11 [1,0,4,0,8,9,6,10,0,7,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37295 : Forces 14 118 11 [1,0,4,0,8,9,6,0,10,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step37296 : Forces 14 118 11 [1,0,4,0,8,9,6,0,0,7,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step20085 : Forces 14 118 10 [1,0,4,0,8,9,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step37291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37292⟩, True.intro⟩, step37293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37294⟩, step37295⟩, True.intro⟩, step37296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20086 : Forces 14 118 10 [1,0,4,0,8,0,6,9,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20087 : Forces 14 118 10 [1,0,4,0,8,0,6,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20088 : Forces 14 118 10 [1,0,4,0,8,0,6,0,0,7,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10665 : Forces 14 118 9 [1,0,4,0,8,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20083⟩, True.intro⟩, step20084⟩, True.intro⟩, step20085⟩, True.intro⟩, step20086⟩, step20087⟩, True.intro⟩, step20088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20089 : Forces 14 118 10 [1,0,4,0,0,8,6,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20090 : Forces 14 118 10 [1,9,4,0,0,8,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step20091 : Forces 14 118 10 [1,0,4,9,0,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082)] ?_
  decide +kernel

theorem step20092 : Forces 14 118 10 [1,0,4,0,9,8,6,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step20093 : Forces 14 118 10 [1,0,4,0,0,8,6,9,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20094 : Forces 14 118 10 [1,0,4,0,0,8,6,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20095 : Forces 14 118 10 [1,0,4,0,0,8,6,0,0,7,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step10666 : Forces 14 118 9 [1,0,4,0,0,8,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20090⟩, True.intro⟩, step20091⟩, step20092⟩, True.intro⟩, True.intro⟩, step20093⟩, step20094⟩, True.intro⟩, step20095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10667 : Forces 14 118 9 [1,0,4,0,0,0,6,8,0,7,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10668 : Forces 14 118 9 [1,0,4,0,0,0,6,0,8,7,0,3,2] [] Required := by
  refine priced 10002 [(291,p 0xd9ab50d5a4b94839544f1883162882),(97,p 0xd9ab50d5a4b94839344f1883162882),(292,p 0xd9ab50d5a4a94839344f1883162882),(291,p 0xd9ab50d5a4a94839344d1483122082),(97,p 0xd9ab50d5a4a9283913cb1083122082),(97,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step10669 : Forces 14 118 9 [1,0,4,0,0,0,6,0,0,7,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f1483162882),(357,p 0x2a99283913cb1083122082),(358,p 0x2a99283913cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4570 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10663⟩, True.intro⟩, step10664⟩, step10665⟩, step10666⟩, True.intro⟩, step10667⟩, step10668⟩, True.intro⟩, step10669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4571 : Forces 14 118 8 [1,0,4,0,0,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(357,p 0xdb6b94839344f1883162882),(357,p 0xdae99283913cb1483122082),(357,p 0xdaa99283913cb1483122082),(358,p 0xdaa99283913cb14830e1882),(357,p 0x2a9a6420e3cd10840e1882)] ?_
  decide +kernel

theorem step4572 : Forces 14 118 8 [1,0,4,0,0,0,0,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f1883162882),(2,p 0x36daa52504d13cd1083122082),(2,p 0xdaa99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20096 : Forces 14 118 10 [1,7,4,0,0,0,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step20097 : Forces 14 118 10 [1,7,4,9,0,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0xdb6a94941344f18a40a51852882942),(476,p 0xdb6a94941344d14a40a51852882942),(477,p 0x36daa52504d13452902946),(476,p 0x1b55529282689a2948)] ?_
  decide +kernel

theorem step20098 : Forces 14 118 10 [1,7,4,0,9,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xdb6a94941344731468a41852082902),(476,p 0xdb6a9494113c631458a41842082102),(1429,p 0x36aa64a5044d18c5122106),(2857,p 0x1525291e318c)] ?_
  decide +kernel

theorem step37297 : Forces 14 118 11 [1,7,4,0,0,9,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step37298 : Forces 14 118 11 [1,7,4,10,0,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step37299 : Forces 14 118 11 [1,7,4,0,10,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x6db54a4a0990730739468c41852082902),(556,p 0x36daa525044839858a41842082102),(1481,p 0x36aa64a5020e7122106),(2593,p 0x5494a439ce),(370,p 0x2a4a52)] ?_
  decide +kernel

theorem step37300 : Forces 14 118 11 [1,7,4,0,0,9,10,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1b55525281a48841842082102),(1666,p 0x1b5494a46922106),(3334,p 0x5494a4294a),(1666,p 0x5294)] ?_
  decide +kernel

theorem step37301 : Forces 14 118 11 [1,7,4,0,0,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step37302 : Forces 14 118 11 [1,7,4,0,0,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a58a41842082102),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step37303 : Forces 14 118 11 [1,7,4,0,0,9,0,6,0,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a9294111ce61a58841842082102),(1904,p 0x2a99294111ce61a2108),(953,p 0x1525291a2108)] ?_
  decide +kernel

theorem step20099 : Forces 14 118 10 [1,7,4,0,0,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37298⟩, step37299⟩, True.intro⟩, step37300⟩, True.intro⟩, step37301⟩, step37302⟩, step37303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20100 : Forces 14 118 10 [1,7,4,0,0,0,9,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0xdb6a94940a49c9a268a41852082902),(889,p 0xdb6a94940949c8a258a41842082102),(111,p 0x1b55525281e6922106),(667,p 0x1b55525281e5922106),(111,p 0x6d54c94a07962108),(56,p 0x1525291e294a),(611,p 0x5494a4294a)] ?_
  decide +kernel

theorem step20101 : Forces 14 118 10 [1,7,4,0,0,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1e6962108)] ?_
  decide +kernel

theorem step20102 : Forces 14 118 10 [1,7,4,0,0,0,0,6,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282689a58a41842082102),(1666,p 0x94a479a294a)] ?_
  decide +kernel

theorem step20103 : Forces 14 118 10 [1,7,4,0,0,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step10670 : Forces 14 118 9 [1,7,4,0,0,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20097⟩, step20098⟩, step20099⟩, step20100⟩, True.intro⟩, step20101⟩, step20102⟩, step20103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4573 : Forces 14 118 8 [1,7,4,0,0,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10670
  decide +kernel

theorem step4574 : Forces 14 118 8 [1,0,4,7,0,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(318,p 0x1b6db35282aaa641481ca31a3082),(19,p 0x1b6d529282689a314818a3162882),(805,p 0x1b6d529282689a314814a3122082),(94,p 0x1b55529282689a294814a3122082),(37,p 0x36aa64a5044f18a50e1882),(281,p 0x36aa64a5044d14a50e1882)] ?_
  decide +kernel

end Pure14L118
