import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5370 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step12248 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step12249 : Forces 15 137 12 [1,3,10,11,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc5992d492a520e4cf18a40a51852882942),(323,p 0xe9cc5992d492a4a0e44f18a40a51852882942),(322,p 0x1d398b2e5a924c941c89e2948),(323,p 0x1d318b2e5a924c941c79a2948),(968,p 0xa528318c)] ?_
  decide +kernel

theorem step22438 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22439 : Forces 15 137 13 [1,3,10,12,11,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39309 : Forces 15 137 16 [1,3,10,0,11,12,6,0,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39310 : Forces 15 137 16 [1,3,10,15,11,12,6,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step39311 : Forces 15 137 16 [1,3,10,0,11,12,6,15,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39312 : Forces 15 137 16 [1,3,10,0,11,12,6,0,8,15,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step39313 : Forces 15 137 16 [1,3,10,0,11,12,6,0,8,0,9,15,5,2] [] Required := by
  refine collision 4 7 10 13 29 ?_
  decide +kernel

theorem step36589 : Forces 15 137 15 [1,3,10,0,11,12,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39311⟩, True.intro⟩, step39312⟩, True.intro⟩, step39313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31349 : Forces 15 137 14 [1,3,10,0,11,12,6,0,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36589
  decide +kernel

theorem step22440 : Forces 15 137 13 [1,3,10,0,11,12,6,0,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step31349
  decide +kernel

theorem step22441 : Forces 15 137 13 [1,3,10,0,11,0,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62cc96a48b520528e4c831468a41852082902),(1053,p 0x3a73165cb524529044731458841842082102),(526,p 0xa528318c)] ?_
  decide +kernel

theorem step22442 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,12,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22443 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,0,9,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12250 : Forces 15 137 12 [1,3,10,0,11,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22439⟩, True.intro⟩, step22440⟩, True.intro⟩, step22441⟩, True.intro⟩, step22442⟩, True.intro⟩, step22443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12251 : Forces 15 137 12 [1,3,10,0,0,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(833,p 0xe9cc5972d49264a0e21061e58841842082102),(417,p 0x14a508420294a)] ?_
  decide +kernel

theorem step12252 : Forces 15 137 12 [1,3,10,0,0,0,6,11,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xe9cc5992d4916a40a51c9a268a41852082902),(1053,p 0x74e62cb96a48a52089e58841842082102),(526,p 0x294a1a294a)] ?_
  decide +kernel

theorem step12253 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,11,9,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41caa278e41862083102),(416,p 0xe9cc58e62873125cb41caa278a41852082902)] ?_
  decide +kernel

theorem step12254 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,0,9,11,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x325a924c941c79e58841842082102),(1666,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step5371 : Forces 15 137 11 [1,3,10,0,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12249⟩, step12250⟩, step12251⟩, True.intro⟩, step12252⟩, True.intro⟩, step12253⟩, True.intro⟩, step12254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5372 : Forces 15 137 11 [1,3,0,10,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1d398b3a72925cb41caa641483c718838c2),(334,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(111,p 0x1d398b325a9254a41c99e39482c518828c2),(444,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12255 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22444 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22445 : Forces 15 137 13 [1,3,11,12,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31350 : Forces 15 137 14 [1,3,11,0,10,12,6,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31351 : Forces 15 137 14 [1,3,11,13,10,12,6,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step41092 : Forces 15 137 17 [1,3,11,0,10,12,6,13,8,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41093 : Forces 15 137 17 [1,3,11,16,10,12,6,13,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step42223 : Forces 15 137 18 [1,3,11,0,10,12,6,13,8,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42224 : Forces 15 137 18 [1,3,11,17,10,12,6,13,8,16,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step42225 : Forces 15 137 18 [1,3,11,0,10,12,6,13,8,16,9,17,5,2] [] Required := by
  refine collision 8 10 11 14 24 ?_
  decide +kernel

theorem step41094 : Forces 15 137 17 [1,3,11,0,10,12,6,13,8,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41095 : Forces 15 137 17 [1,3,11,0,10,12,6,13,8,0,9,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39314 : Forces 15 137 16 [1,3,11,0,10,12,6,13,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41094⟩, True.intro⟩, step41095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36590 : Forces 15 137 15 [1,3,11,0,10,12,6,13,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39314
  decide +kernel

theorem step31352 : Forces 15 137 14 [1,3,11,0,10,12,6,13,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step36590
  decide +kernel

theorem step31353 : Forces 15 137 14 [1,3,11,0,10,12,6,0,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step31354 : Forces 15 137 14 [1,3,11,0,10,12,6,0,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step22446 : Forces 15 137 13 [1,3,11,0,10,12,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31352⟩, True.intro⟩, step31353⟩, True.intro⟩, step31354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22447 : Forces 15 137 13 [1,3,11,0,10,0,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62cc96a48b520528e4c831468a41852082902),(1053,p 0x3a73165cb524529044731458841842082102),(526,p 0xa528318c)] ?_
  decide +kernel

theorem step22448 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,12,9,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22449 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,0,9,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12256 : Forces 15 137 12 [1,3,11,0,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22445⟩, True.intro⟩, step22446⟩, True.intro⟩, step22447⟩, True.intro⟩, step22448⟩, True.intro⟩, step22449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12257 : Forces 15 137 12 [1,3,0,11,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 147 [(10,p 0xe9cc59d31492e520e4c831439882c518828c2),(4,p 0xe9cc5992d492a4a0e4c831439882c518828c2),(1,p 0xe9cc5992d49264a0e44731439882c518828c2),(2,p 0xe9cc5972d49264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step22450 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31355 : Forces 15 137 14 [1,3,12,0,10,11,6,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31356 : Forces 15 137 14 [1,3,12,13,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step31357 : Forces 15 137 14 [1,3,12,0,10,11,6,13,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step31358 : Forces 15 137 14 [1,3,12,0,10,11,6,0,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31359 : Forces 15 137 14 [1,3,12,0,10,11,6,0,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step22451 : Forces 15 137 13 [1,3,12,0,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31357⟩, True.intro⟩, step31358⟩, True.intro⟩, step31359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22452 : Forces 15 137 13 [1,3,0,12,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22453 : Forces 15 137 13 [1,3,0,0,10,11,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step22454 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step22455 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12258 : Forces 15 137 12 [1,3,0,0,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22451⟩, step22452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22453⟩, True.intro⟩, step22454⟩, True.intro⟩, step22455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12259 : Forces 15 137 12 [1,3,0,0,10,0,6,11,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step12260 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,11,9,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12261 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,0,9,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5373 : Forces 15 137 11 [1,3,0,0,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12256⟩, step12257⟩, True.intro⟩, step12258⟩, True.intro⟩, step12259⟩, True.intro⟩, step12260⟩, True.intro⟩, step12261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12262 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12263 : Forces 15 137 12 [1,3,11,0,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(833,p 0xe9cc5972d49264a0e21061e58841842082102),(417,p 0x14a508420294a)] ?_
  decide +kernel

theorem step12264 : Forces 15 137 12 [1,3,0,11,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9cc59d39492e5a0e29062641483c618830c2),(322,p 0xe9cc5992d492a4a0e21061e314824418820c2),(323,p 0xe9cc5972d492a4a0e21061e314824418820c2),(322,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22456 : Forces 15 137 13 [1,3,0,0,11,10,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22457 : Forces 15 137 13 [1,3,12,0,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22458 : Forces 15 137 13 [1,3,0,12,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22459 : Forces 15 137 13 [1,3,0,0,11,10,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step22460 : Forces 15 137 13 [1,3,0,0,11,10,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step22461 : Forces 15 137 13 [1,3,0,0,11,10,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12265 : Forces 15 137 12 [1,3,0,0,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step22456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22457⟩, step22458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22459⟩, True.intro⟩, step22460⟩, True.intro⟩, step22461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12266 : Forces 15 137 12 [1,3,0,0,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12267 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12268 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5374 : Forces 15 137 11 [1,3,0,0,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12263⟩, step12264⟩, step12265⟩, True.intro⟩, True.intro⟩, step12266⟩, True.intro⟩, step12267⟩, True.intro⟩, step12268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5375 : Forces 15 137 11 [1,3,0,0,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5376 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5377 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2407 : Forces 15 137 10 [1,3,0,0,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5371⟩, step5372⟩, step5373⟩, step5374⟩, True.intro⟩, step5375⟩, True.intro⟩, step5376⟩, True.intro⟩, step5377⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
