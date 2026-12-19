import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5346 : Forces 15 137 11 [1,3,0,0,9,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12157 : Forces 15 137 12 [1,3,10,0,9,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step12158 : Forces 15 137 12 [1,3,10,11,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step22324 : Forces 15 137 13 [1,3,10,0,9,11,6,0,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step22325 : Forces 15 137 13 [1,3,10,12,9,11,6,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step22326 : Forces 15 137 13 [1,3,10,0,9,11,6,12,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step22327 : Forces 15 137 13 [1,3,10,0,9,11,6,0,8,12,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39288 : Forces 15 137 16 [1,3,10,0,9,11,6,0,8,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39289 : Forces 15 137 16 [1,3,10,15,9,11,6,0,8,0,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39290 : Forces 15 137 16 [1,3,10,0,9,11,6,15,8,0,12,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x1d398b3a72922d4816a38a51888e41872083902),(682,p 0x74e62cb96a48a52068a41852082902),(3182,p 0xc6305294)] ?_
  decide +kernel

theorem step39291 : Forces 15 137 16 [1,3,10,0,9,11,6,0,8,15,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a1cc4972d0714830941478e41872083902),(3,p 0xc6304210)] ?_
  decide +kernel

theorem step39292 : Forces 15 137 16 [1,3,10,0,9,11,6,0,8,0,12,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step36580 : Forces 15 137 15 [1,3,10,0,9,11,6,0,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step39288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39290⟩, True.intro⟩, step39291⟩, True.intro⟩, step39292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31315 : Forces 15 137 14 [1,3,10,0,9,11,6,0,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36580
  decide +kernel

theorem step22328 : Forces 15 137 13 [1,3,10,0,9,11,6,0,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31315
  decide +kernel

theorem step22329 : Forces 15 137 13 [1,3,10,0,9,11,6,0,8,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12159 : Forces 15 137 12 [1,3,10,0,9,11,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22326⟩, True.intro⟩, step22327⟩, step22328⟩, step22329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12160 : Forces 15 137 12 [1,3,10,0,9,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xebae96a48b520528e4c831468a41852082902),(930,p 0xebac96a48a520528e4c831458a41852082902),(465,p 0x3abaa52923c63142108),(232,p 0x5ca528318c)] ?_
  decide +kernel

theorem step22330 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22331 : Forces 15 137 13 [1,3,10,12,9,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22332 : Forces 15 137 13 [1,3,10,0,9,12,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step22333 : Forces 15 137 13 [1,3,10,0,9,0,6,12,8,11,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39293 : Forces 15 137 16 [1,3,10,0,9,0,6,0,8,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39294 : Forces 15 137 16 [1,3,10,15,9,0,6,0,8,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863125ca41c99062873103186),(2,p 0x1d398b2a4a0e4473143188),(2,p 0x1cc61321071e318a)] ?_
  decide +kernel

theorem step41076 : Forces 15 137 17 [1,3,10,0,9,15,6,0,8,11,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41077 : Forces 15 137 17 [1,3,10,16,9,15,6,0,8,11,12,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step41078 : Forces 15 137 17 [1,3,10,0,9,15,6,16,8,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step41079 : Forces 15 137 17 [1,3,10,0,9,15,6,0,8,11,12,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39295 : Forces 15 137 16 [1,3,10,0,9,15,6,0,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step41076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39296 : Forces 15 137 16 [1,3,10,0,9,0,6,15,8,11,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step39297 : Forces 15 137 16 [1,3,10,0,9,0,6,0,8,11,12,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step36581 : Forces 15 137 15 [1,3,10,0,9,0,6,0,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step39293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39294⟩, True.intro⟩, step39295⟩, True.intro⟩, step39296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31316 : Forces 15 137 14 [1,3,10,0,9,0,6,0,8,11,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36581
  decide +kernel

theorem step22334 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,11,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31316
  decide +kernel

theorem step22335 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12161 : Forces 15 137 12 [1,3,10,0,9,0,6,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22331⟩, True.intro⟩, step22332⟩, True.intro⟩, step22333⟩, True.intro⟩, True.intro⟩, step22334⟩, step22335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22336 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22337 : Forces 15 137 13 [1,3,10,12,9,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39298 : Forces 15 137 16 [1,3,10,0,9,12,6,0,8,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39299 : Forces 15 137 16 [1,3,10,15,9,12,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39300 : Forces 15 137 16 [1,3,10,0,9,12,6,15,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step41080 : Forces 15 137 17 [1,3,10,0,9,12,6,0,8,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41081 : Forces 15 137 17 [1,3,10,16,9,12,6,0,8,15,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step41082 : Forces 15 137 17 [1,3,10,0,9,12,6,16,8,15,11,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step41083 : Forces 15 137 17 [1,3,10,0,9,12,6,0,8,15,11,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step39301 : Forces 15 137 16 [1,3,10,0,9,12,6,0,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step41080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39302 : Forces 15 137 16 [1,3,10,0,9,12,6,0,8,0,11,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x5cb524992838841858841842082102),(1,p 0x5294)] ?_
  decide +kernel

theorem step36582 : Forces 15 137 15 [1,3,10,0,9,12,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39300⟩, True.intro⟩, step39301⟩, True.intro⟩, step39302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31317 : Forces 15 137 14 [1,3,10,0,9,12,6,0,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36582
  decide +kernel

theorem step22338 : Forces 15 137 13 [1,3,10,0,9,12,6,0,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31317
  decide +kernel

theorem step22339 : Forces 15 137 13 [1,3,10,0,9,0,6,12,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62cc96a48b520528e4c831468a41852082902),(1053,p 0x3a73165cb524529044731458841842082102),(526,p 0xa528318c)] ?_
  decide +kernel

theorem step39303 : Forces 15 137 16 [1,3,10,0,9,0,6,0,8,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39304 : Forces 15 137 16 [1,3,10,15,9,0,6,0,8,12,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863125ca41c99062873103186),(2,p 0x1d398b2a4a0e4473143188),(2,p 0x1cc61321071e318a)] ?_
  decide +kernel

theorem step41084 : Forces 15 137 17 [1,3,10,0,9,15,6,0,8,12,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41085 : Forces 15 137 17 [1,3,10,16,9,15,6,0,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step41086 : Forces 15 137 17 [1,3,10,0,9,15,6,16,8,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step41087 : Forces 15 137 17 [1,3,10,0,9,15,6,0,8,12,11,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39305 : Forces 15 137 16 [1,3,10,0,9,15,6,0,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step41084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39306 : Forces 15 137 16 [1,3,10,0,9,0,6,15,8,12,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step39307 : Forces 15 137 16 [1,3,10,0,9,0,6,0,8,12,11,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step36583 : Forces 15 137 15 [1,3,10,0,9,0,6,0,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step39303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39304⟩, True.intro⟩, step39305⟩, True.intro⟩, step39306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31318 : Forces 15 137 14 [1,3,10,0,9,0,6,0,8,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36583
  decide +kernel

theorem step22340 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31318
  decide +kernel

theorem step22341 : Forces 15 137 13 [1,3,10,0,9,0,6,0,8,0,11,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12162 : Forces 15 137 12 [1,3,10,0,9,0,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22337⟩, True.intro⟩, step22338⟩, True.intro⟩, step22339⟩, True.intro⟩, step22340⟩, True.intro⟩, step22341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12163 : Forces 15 137 12 [1,3,10,0,9,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7572d49264a0e3c731458a41842082102),(666,p 0x7572949264a0e3c731458841842082102),(1000,p 0x5d5294926420e3c63142108),(1667,p 0x5d529491084063182108)] ?_
  decide +kernel

theorem step5347 : Forces 15 137 11 [1,3,10,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12158⟩, True.intro⟩, step12159⟩, True.intro⟩, step12160⟩, True.intro⟩, step12161⟩, step12162⟩, step12163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5348 : Forces 15 137 11 [1,3,0,10,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d75d2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12164 : Forces 15 137 12 [1,3,0,0,9,10,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step12165 : Forces 15 137 12 [1,3,11,0,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(267,p 0xebae9ca4972d0714830941488e41872083902),(266,p 0xebae9ca4972d0714830941478e41872083902),(800,p 0x3abaa52924c841c2108),(400,p 0x3ab94a5084202108)] ?_
  decide +kernel

theorem step12166 : Forces 15 137 12 [1,3,0,11,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step12167 : Forces 15 137 12 [1,3,0,0,9,10,6,11,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step12168 : Forces 15 137 12 [1,3,0,0,9,10,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step22342 : Forces 15 137 13 [1,3,0,0,9,10,6,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22343 : Forces 15 137 13 [1,3,12,0,9,10,6,0,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22344 : Forces 15 137 13 [1,3,0,12,9,10,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step22345 : Forces 15 137 13 [1,3,0,0,9,10,6,12,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step22346 : Forces 15 137 13 [1,3,0,0,9,10,6,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22347 : Forces 15 137 13 [1,3,0,0,9,10,6,0,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12169 : Forces 15 137 12 [1,3,0,0,9,10,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22343⟩, step22344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22345⟩, True.intro⟩, step22346⟩, True.intro⟩, step22347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12170 : Forces 15 137 12 [1,3,0,0,9,10,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5349 : Forces 15 137 11 [1,3,0,0,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12165⟩, step12166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12167⟩, True.intro⟩, step12168⟩, step12169⟩, step12170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5350 : Forces 15 137 11 [1,3,0,0,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(567,p 0x1d75d314916a40a51c992628f2c518828c2),(355,p 0x1d7592d4914a40a51c990628d2c518828c2),(142,p 0xebab96a48a52088e628b24418820c2),(142,p 0x75954a52478c628b1c318818c2),(71,p 0x75754a52478c62891c318818c2),(71,p 0x1d5d529490e63091c318818c2)] ?_
  decide +kernel

theorem step12171 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22348 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22349 : Forces 15 137 13 [1,3,11,12,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22350 : Forces 15 137 13 [1,3,11,0,9,12,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step22351 : Forces 15 137 13 [1,3,11,0,9,0,6,12,8,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22352 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,10,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22353 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,10,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step12172 : Forces 15 137 12 [1,3,11,0,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22349⟩, True.intro⟩, step22350⟩, True.intro⟩, step22351⟩, True.intro⟩, True.intro⟩, step22352⟩, step22353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12173 : Forces 15 137 12 [1,3,0,11,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12174 : Forces 15 137 12 [1,3,0,0,9,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12175 : Forces 15 137 12 [1,3,0,0,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 10002 [(163,p 0xeba72d4316916b40b59ca92628f2c518828c2),(487,p 0x75d396a18b48b5a0992628f2c518828c2),(326,p 0x3ae98b50b5a4990628d2c518828c2),(162,p 0x74b5ac78c628b1c318818c2),(244,p 0x1d2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step12176 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12177 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5351 : Forces 15 137 11 [1,3,0,0,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12172⟩, step12173⟩, True.intro⟩, step12174⟩, True.intro⟩, step12175⟩, True.intro⟩, True.intro⟩, step12176⟩, step12177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12178 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22354 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22355 : Forces 15 137 13 [1,3,11,12,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31319 : Forces 15 137 14 [1,3,11,0,9,12,6,0,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31320 : Forces 15 137 14 [1,3,11,13,9,12,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step31321 : Forces 15 137 14 [1,3,11,0,9,12,6,13,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step31322 : Forces 15 137 14 [1,3,11,0,9,12,6,0,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31323 : Forces 15 137 14 [1,3,11,0,9,12,6,0,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step22356 : Forces 15 137 13 [1,3,11,0,9,12,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31321⟩, True.intro⟩, step31322⟩, True.intro⟩, step31323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31324 : Forces 15 137 14 [1,3,11,0,9,0,6,12,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step31325 : Forces 15 137 14 [1,3,11,13,9,0,6,12,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step41088 : Forces 15 137 17 [1,3,11,0,9,13,6,12,8,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41089 : Forces 15 137 17 [1,3,11,16,9,13,6,12,8,0,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step41090 : Forces 15 137 17 [1,3,11,0,9,13,6,12,8,16,10,0,5,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step41091 : Forces 15 137 17 [1,3,11,0,9,13,6,12,8,0,10,16,5,2] [] Required := by
  refine collision 5 8 10 13 31 ?_
  decide +kernel

theorem step39308 : Forces 15 137 16 [1,3,11,0,9,13,6,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41090⟩, True.intro⟩, step41091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36584 : Forces 15 137 15 [1,3,11,0,9,13,6,12,8,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39308
  decide +kernel

theorem step31326 : Forces 15 137 14 [1,3,11,0,9,13,6,12,8,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36584
  decide +kernel

theorem step31327 : Forces 15 137 14 [1,3,11,0,9,0,6,12,8,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step31328 : Forces 15 137 14 [1,3,11,0,9,0,6,12,8,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step22357 : Forces 15 137 13 [1,3,11,0,9,0,6,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31325⟩, True.intro⟩, step31326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31327⟩, True.intro⟩, step31328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22358 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,12,10,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22359 : Forces 15 137 13 [1,3,11,0,9,0,6,0,8,0,10,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12179 : Forces 15 137 12 [1,3,11,0,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22355⟩, True.intro⟩, step22356⟩, True.intro⟩, step22357⟩, True.intro⟩, step22358⟩, True.intro⟩, step22359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12180 : Forces 15 137 12 [1,3,0,11,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 147 [(10,p 0xe9cc59d31492e520e4c831439882c518828c2),(4,p 0xe9cc5992d492a4a0e4c831439882c518828c2),(1,p 0xe9cc5992d49264a0e44731439882c518828c2),(2,p 0xe9cc5972d49264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step22360 : Forces 15 137 13 [1,3,0,0,9,11,6,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31329 : Forces 15 137 14 [1,3,12,0,9,11,6,0,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31330 : Forces 15 137 14 [1,3,12,13,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step36585 : Forces 15 137 15 [1,3,12,0,9,11,6,13,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36586 : Forces 15 137 15 [1,3,12,14,9,11,6,13,8,0,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step36587 : Forces 15 137 15 [1,3,12,0,9,11,6,13,8,14,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step36588 : Forces 15 137 15 [1,3,12,0,9,11,6,13,8,0,10,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step31331 : Forces 15 137 14 [1,3,12,0,9,11,6,13,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step36585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36587⟩, True.intro⟩, step36588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31332 : Forces 15 137 14 [1,3,12,0,9,11,6,0,8,13,10,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step31333 : Forces 15 137 14 [1,3,12,0,9,11,6,0,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step22361 : Forces 15 137 13 [1,3,12,0,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step31329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31331⟩, True.intro⟩, step31332⟩, True.intro⟩, step31333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22362 : Forces 15 137 13 [1,3,0,12,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d071483094144a083c718838c2)] ?_
  decide +kernel

theorem step22363 : Forces 15 137 13 [1,3,0,0,9,11,6,12,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step22364 : Forces 15 137 13 [1,3,0,0,9,11,6,0,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22365 : Forces 15 137 13 [1,3,0,0,9,11,6,0,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12181 : Forces 15 137 12 [1,3,0,0,9,11,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22361⟩, step22362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22363⟩, True.intro⟩, step22364⟩, True.intro⟩, step22365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12182 : Forces 15 137 12 [1,3,0,0,9,0,6,11,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step12183 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,11,10,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12184 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,0,10,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5352 : Forces 15 137 11 [1,3,0,0,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12179⟩, step12180⟩, True.intro⟩, step12181⟩, True.intro⟩, step12182⟩, True.intro⟩, step12183⟩, True.intro⟩, step12184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12185 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12186 : Forces 15 137 12 [1,3,11,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step12187 : Forces 15 137 12 [1,3,0,11,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12188 : Forces 15 137 12 [1,3,0,0,9,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step12189 : Forces 15 137 12 [1,3,0,0,9,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22366 : Forces 15 137 13 [1,3,0,0,9,0,6,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22367 : Forces 15 137 13 [1,3,12,0,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22368 : Forces 15 137 13 [1,3,0,12,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31334 : Forces 15 137 14 [1,3,0,0,9,12,6,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250610828f34518828c2),(2,p 0x1d2d6a16b495250710830d24418820c2),(2,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step31335 : Forces 15 137 14 [1,3,13,0,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31336 : Forces 15 137 14 [1,3,0,13,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 9998 [(145,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(580,p 0xe9cb50c5a4a948389418420a2c518828c2),(289,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31337 : Forces 15 137 14 [1,3,0,0,9,12,6,13,8,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31338 : Forces 15 137 14 [1,3,0,0,9,12,6,0,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step22369 : Forces 15 137 13 [1,3,0,0,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step31334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31335⟩, step31336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31337⟩, True.intro⟩, True.intro⟩, step31338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22370 : Forces 15 137 13 [1,3,0,0,9,0,6,12,8,11,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step22371 : Forces 15 137 13 [1,3,0,0,9,0,6,0,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12190 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step22366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22367⟩, step22368⟩, True.intro⟩, step22369⟩, True.intro⟩, step22370⟩, True.intro⟩, True.intro⟩, step22371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12191 : Forces 15 137 12 [1,3,0,0,9,0,6,0,8,0,11,10,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5353 : Forces 15 137 11 [1,3,0,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12186⟩, step12187⟩, True.intro⟩, step12188⟩, True.intro⟩, step12189⟩, True.intro⟩, step12190⟩, step12191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2403 : Forces 15 137 10 [1,3,0,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5347⟩, step5348⟩, True.intro⟩, step5349⟩, True.intro⟩, step5350⟩, True.intro⟩, step5351⟩, step5352⟩, step5353⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
