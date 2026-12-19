import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6058 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step14005 : Forces 15 137 12 [1,3,10,0,0,0,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step14006 : Forces 15 137 12 [1,3,10,11,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(617,p 0xe9cc5992d492e520e4cf18a40a51852882942),(494,p 0xe9cc5992d492a4a0e44f18a40a51852882942),(370,p 0x1d398b2e5a924c941c79a2948),(618,p 0xa528318c)] ?_
  decide +kernel

theorem step24946 : Forces 15 137 13 [1,3,10,0,11,0,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24947 : Forces 15 137 13 [1,3,10,12,11,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39857 : Forces 15 137 16 [1,3,10,0,11,12,9,0,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39858 : Forces 15 137 16 [1,3,10,15,11,12,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a731674e524b94838a4184a0a),(1191,p 0x1d398b2e5a9254941c420c)] ?_
  decide +kernel

theorem step39859 : Forces 15 137 16 [1,3,10,0,11,12,9,15,6,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39860 : Forces 15 137 16 [1,3,10,0,11,12,9,0,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step39861 : Forces 15 137 16 [1,3,10,0,11,12,9,0,6,0,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step37252 : Forces 15 137 15 [1,3,10,0,11,12,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39859⟩, True.intro⟩, step39860⟩, True.intro⟩, step39861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33006 : Forces 15 137 14 [1,3,10,0,11,12,9,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37252
  decide +kernel

theorem step24948 : Forces 15 137 13 [1,3,10,0,11,12,9,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step33006
  decide +kernel

theorem step24949 : Forces 15 137 13 [1,3,10,0,11,0,9,12,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c831468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24950 : Forces 15 137 13 [1,3,10,0,11,0,9,0,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24951 : Forces 15 137 13 [1,3,10,0,11,0,9,0,6,0,8,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step14007 : Forces 15 137 12 [1,3,10,0,11,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24947⟩, True.intro⟩, step24948⟩, True.intro⟩, step24949⟩, True.intro⟩, step24950⟩, True.intro⟩, step24951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14008 : Forces 15 137 12 [1,3,10,0,0,11,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(416,p 0xe9cc5972d492a4a0e21061e58841842082102),(417,p 0xe9cc5972d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step14009 : Forces 15 137 12 [1,3,10,0,0,0,9,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52089e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step14010 : Forces 15 137 12 [1,3,10,0,0,0,9,0,6,11,8,0,5,2] [] Required := by
  refine priced 10004 [(183,p 0xe9cc58e62873125cb41caa678c41862083102),(342,p 0xe9cc58e62873125cb41caa278c41862083102),(183,p 0xe9cc58e62873125cb41caa278c41852082902),(91,p 0xe9cc58e62873125ca41c99e68a41852082902),(46,p 0x74e62c63145ca41c99e58841842082102),(23,p 0x3a63164c941c79a58841842082102)] ?_
  decide +kernel

theorem step14011 : Forces 15 137 12 [1,3,10,0,0,0,9,0,6,0,8,11,5,2] [] Required := by
  refine priced 10001 [(588,p 0x325a9254941c89e68841842082102),(588,p 0x325a924c941c79e58841842082102),(589,p 0x2e5a924c941c79e58841842082102),(588,p 0x2a52924c841c79a2108)] ?_
  decide +kernel

theorem step6059 : Forces 15 137 11 [1,3,10,0,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step14005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14006⟩, step14007⟩, step14008⟩, True.intro⟩, step14009⟩, True.intro⟩, step14010⟩, True.intro⟩, step14011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6060 : Forces 15 137 11 [1,3,0,10,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(139,p 0x1d398b3a72925cb41caa641483c618830c2),(278,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(277,p 0x1d398b2e5a9254941c89e31482c418820c2),(278,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step14012 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24952 : Forces 15 137 13 [1,3,11,0,10,0,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24953 : Forces 15 137 13 [1,3,11,12,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step33007 : Forces 15 137 14 [1,3,11,0,10,12,9,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33008 : Forces 15 137 14 [1,3,11,13,10,12,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step33009 : Forces 15 137 14 [1,3,11,0,10,12,9,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step33010 : Forces 15 137 14 [1,3,11,0,10,12,9,0,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step33011 : Forces 15 137 14 [1,3,11,0,10,12,9,0,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step24954 : Forces 15 137 13 [1,3,11,0,10,12,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step33007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33009⟩, True.intro⟩, step33010⟩, True.intro⟩, step33011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24955 : Forces 15 137 13 [1,3,11,0,10,0,9,12,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c831468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24956 : Forces 15 137 13 [1,3,11,0,10,0,9,0,6,12,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24957 : Forces 15 137 13 [1,3,11,0,10,0,9,0,6,0,8,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step14013 : Forces 15 137 12 [1,3,11,0,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24953⟩, True.intro⟩, step24954⟩, True.intro⟩, step24955⟩, True.intro⟩, step24956⟩, True.intro⟩, step24957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14014 : Forces 15 137 12 [1,3,0,11,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step24958 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step33012 : Forces 15 137 14 [1,3,12,0,10,11,9,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33013 : Forces 15 137 14 [1,3,12,13,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step37253 : Forces 15 137 15 [1,3,12,0,10,11,9,13,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37254 : Forces 15 137 15 [1,3,12,14,10,11,9,13,6,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step37255 : Forces 15 137 15 [1,3,12,0,10,11,9,13,6,14,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step37256 : Forces 15 137 15 [1,3,12,0,10,11,9,13,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step33014 : Forces 15 137 14 [1,3,12,0,10,11,9,13,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37255⟩, True.intro⟩, step37256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33015 : Forces 15 137 14 [1,3,12,0,10,11,9,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step33016 : Forces 15 137 14 [1,3,12,0,10,11,9,0,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24959 : Forces 15 137 13 [1,3,12,0,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step33012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33014⟩, True.intro⟩, step33015⟩, True.intro⟩, step33016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24960 : Forces 15 137 13 [1,3,0,12,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24961 : Forces 15 137 13 [1,3,0,0,10,11,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24962 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step24963 : Forces 15 137 13 [1,3,0,0,10,11,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14015 : Forces 15 137 12 [1,3,0,0,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24959⟩, step24960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24961⟩, True.intro⟩, step24962⟩, True.intro⟩, step24963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14016 : Forces 15 137 12 [1,3,0,0,10,0,9,11,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(222,p 0x74e62cb96a48a52098e628d24418820c2),(444,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step14017 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step14018 : Forces 15 137 12 [1,3,0,0,10,0,9,0,6,0,8,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step6061 : Forces 15 137 11 [1,3,0,0,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step14012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14013⟩, step14014⟩, True.intro⟩, step14015⟩, True.intro⟩, step14016⟩, True.intro⟩, step14017⟩, True.intro⟩, step14018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14019 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step14020 : Forces 15 137 12 [1,3,11,0,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0xe9cc59d39492e5a0e29062678c41862083102),(151,p 0xe9cc5972d492a4a0e25061e68a41842082102),(606,p 0xe9cc5972d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step14021 : Forces 15 137 12 [1,3,0,11,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24964 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step33017 : Forces 15 137 14 [1,3,12,0,11,10,9,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33018 : Forces 15 137 14 [1,3,12,13,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step33019 : Forces 15 137 14 [1,3,12,0,11,10,9,13,6,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step33020 : Forces 15 137 14 [1,3,12,0,11,10,9,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step33021 : Forces 15 137 14 [1,3,12,0,11,10,9,0,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24965 : Forces 15 137 13 [1,3,12,0,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step33017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33019⟩, True.intro⟩, step33020⟩, True.intro⟩, step33021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24966 : Forces 15 137 13 [1,3,0,12,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24967 : Forces 15 137 13 [1,3,0,0,11,10,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24968 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,12,8,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step24969 : Forces 15 137 13 [1,3,0,0,11,10,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14022 : Forces 15 137 12 [1,3,0,0,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24965⟩, step24966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24967⟩, True.intro⟩, step24968⟩, True.intro⟩, step24969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14023 : Forces 15 137 12 [1,3,0,0,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step14024 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step14025 : Forces 15 137 12 [1,3,0,0,0,10,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6062 : Forces 15 137 11 [1,3,0,0,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step14019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14020⟩, step14021⟩, step14022⟩, True.intro⟩, True.intro⟩, step14023⟩, True.intro⟩, step14024⟩, True.intro⟩, step14025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6063 : Forces 15 137 11 [1,3,0,0,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6064 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step6065 : Forces 15 137 11 [1,3,0,0,0,0,9,0,6,0,8,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2558 : Forces 15 137 10 [1,3,0,0,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step6058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6059⟩, step6060⟩, step6061⟩, step6062⟩, True.intro⟩, step6063⟩, True.intro⟩, step6064⟩, True.intro⟩, step6065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6066 : Forces 15 137 11 [1,3,0,0,0,0,0,9,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step6067 : Forces 15 137 11 [1,3,10,0,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6318294a1e6962108)] ?_
  decide +kernel

theorem step6068 : Forces 15 137 11 [1,3,0,10,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step14026 : Forces 15 137 12 [1,3,0,0,10,0,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step14027 : Forces 15 137 12 [1,3,11,0,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step14028 : Forces 15 137 12 [1,3,0,11,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24970 : Forces 15 137 13 [1,3,0,0,10,11,0,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24971 : Forces 15 137 13 [1,3,12,0,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step24972 : Forces 15 137 13 [1,3,0,12,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24973 : Forces 15 137 13 [1,3,0,0,10,11,12,9,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24974 : Forces 15 137 13 [1,3,0,0,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24975 : Forces 15 137 13 [1,3,0,0,10,11,0,9,6,0,8,12,5,2] [] Required := by
  refine priced 10002 [(119,p 0x1d39491ca41728e612729134618830c2),(238,p 0x1d314916a41324e610728d2c518828c2),(953,p 0x172d4914a41320e60e728d24418820c2),(238,p 0x5ca52488e730b1c318818c2)] ?_
  decide +kernel

theorem step14029 : Forces 15 137 12 [1,3,0,0,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24971⟩, step24972⟩, True.intro⟩, True.intro⟩, step24973⟩, True.intro⟩, True.intro⟩, step24974⟩, True.intro⟩, step24975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14030 : Forces 15 137 12 [1,3,0,0,10,0,11,9,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(222,p 0x74e62cb96a48a52098e628d24418820c2),(444,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step14031 : Forces 15 137 12 [1,3,0,0,10,0,0,9,6,11,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step14032 : Forces 15 137 12 [1,3,0,0,10,0,0,9,6,0,8,11,5,2] [] Required := by
  refine priced 10001 [(116,p 0x3a729239482ea92629134618830c2),(233,p 0x3a62922d4826990628d2c518828c2),(930,p 0x2e5a9229482688e628d24418820c2),(233,p 0x2e529229482678c628b24318818c2)] ?_
  decide +kernel

theorem step6069 : Forces 15 137 11 [1,3,0,0,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step14026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14027⟩, step14028⟩, True.intro⟩, step14029⟩, step14030⟩, True.intro⟩, True.intro⟩, step14031⟩, True.intro⟩, step14032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14033 : Forces 15 137 12 [1,3,0,0,0,10,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step14034 : Forces 15 137 12 [1,3,11,0,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step14035 : Forces 15 137 12 [1,3,0,11,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24976 : Forces 15 137 13 [1,3,0,0,11,10,0,9,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24977 : Forces 15 137 13 [1,3,12,0,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step24978 : Forces 15 137 13 [1,3,0,12,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24979 : Forces 15 137 13 [1,3,0,0,11,10,12,9,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step24980 : Forces 15 137 13 [1,3,0,0,11,10,0,9,6,12,8,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24981 : Forces 15 137 13 [1,3,0,0,11,10,0,9,6,0,8,12,5,2] [] Required := by
  refine priced 10002 [(119,p 0x1d39491ca41728e612729134618830c2),(238,p 0x1d314916a41324e610728d2c518828c2),(953,p 0x172d4914a41320e60e728d24418820c2),(238,p 0x5ca52488e730b1c318818c2)] ?_
  decide +kernel

theorem step14036 : Forces 15 137 12 [1,3,0,0,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24977⟩, step24978⟩, True.intro⟩, True.intro⟩, step24979⟩, True.intro⟩, True.intro⟩, step24980⟩, True.intro⟩, step24981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14037 : Forces 15 137 12 [1,3,0,0,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step14038 : Forces 15 137 12 [1,3,0,0,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step14039 : Forces 15 137 12 [1,3,0,0,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step6070 : Forces 15 137 11 [1,3,0,0,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step14033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14034⟩, step14035⟩, step14036⟩, True.intro⟩, step14037⟩, True.intro⟩, True.intro⟩, step14038⟩, True.intro⟩, step14039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6071 : Forces 15 137 11 [1,3,0,0,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6072 : Forces 15 137 11 [1,3,0,0,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine priced 1000001 [(11905,p 0xe9cc58e62873125554cf34618830c2),(23809,p 0xe9cc58e62873125554cf34518828c2),(11905,p 0xe9cc58e62873125534cf34518828c2),(47619,p 0x3a73164d13cd2c418820c2),(11905,p 0x3a73164d13cb2c418820c2),(11905,p 0x73184cf34b24318818c2),(11904,p 0x731844f3491c318818c2)] ?_
  decide +kernel

theorem step6073 : Forces 15 137 11 [1,3,0,0,0,0,0,9,6,0,8,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2559 : Forces 15 137 10 [1,3,0,0,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step6066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6067⟩, step6068⟩, step6069⟩, step6070⟩, step6071⟩, True.intro⟩, True.intro⟩, step6072⟩, True.intro⟩, step6073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2560 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x3a7316398a1cc4975d544f34518828c2),(606,p 0x3a7316398a18c49755344f34518828c2),(151,p 0x3a7316398a18c4975533cd2c518828c2),(152,p 0x1cc61344f3491c318818c2),(151,p 0x18c6113cf2c91c318818c2),(152,p 0x3c631818c6)] ?_
  decide +kernel

theorem step2561 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,0,8,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9ca4975534cf2c518828c2),(967,p 0xb96a4954d13cd24418820c2),(323,p 0xb94a4933cf34b24318818c2)] ?_
  decide +kernel

theorem step2562 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3ae98a49755344f34518828c2),(2,p 0x3ab96a4954d13cd24418820c2),(2,p 0x2ea94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step2563 : Forces 15 137 10 [1,3,9,0,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

theorem step6074 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step6075 : Forces 15 137 11 [1,3,10,9,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14040 : Forces 15 137 12 [1,3,0,9,10,0,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step14041 : Forces 15 137 12 [1,3,11,9,10,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14042 : Forces 15 137 12 [1,3,0,9,10,11,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x75d39492ea92730939441c834618830c2),(166,p 0x7592d492a992730739439c82c518828c2),(167,p 0x1754a5249a239cc1c318818c2)] ?_
  decide +kernel

theorem step24982 : Forces 15 137 13 [1,3,0,9,10,0,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24983 : Forces 15 137 13 [1,3,12,9,10,0,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37257 : Forces 15 137 15 [1,3,0,9,10,12,11,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37258 : Forces 15 137 15 [1,3,14,9,10,12,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step37259 : Forces 15 137 15 [1,3,0,9,10,12,11,14,6,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step37260 : Forces 15 137 15 [1,3,0,9,10,12,11,0,6,14,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74c5a85ad254941c420c2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step37261 : Forces 15 137 15 [1,3,0,9,10,12,11,0,6,0,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33022 : Forces 15 137 14 [1,3,0,9,10,12,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37259⟩, True.intro⟩, step37260⟩, step37261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24984 : Forces 15 137 13 [1,3,0,9,10,12,11,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33022
  decide +kernel

theorem step37262 : Forces 15 137 15 [1,3,0,9,10,0,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37263 : Forces 15 137 15 [1,3,14,9,10,0,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41450 : Forces 15 137 17 [1,3,0,9,10,14,11,12,6,0,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step41451 : Forces 15 137 17 [1,3,16,9,10,14,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step42332 : Forces 15 137 18 [1,3,0,9,10,14,11,12,6,16,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42333 : Forces 15 137 18 [1,3,17,9,10,14,11,12,6,16,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step42334 : Forces 15 137 18 [1,3,0,9,10,14,11,12,6,16,17,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step41452 : Forces 15 137 17 [1,3,0,9,10,14,11,12,6,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step42332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41453 : Forces 15 137 17 [1,3,0,9,10,14,11,12,6,0,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39862 : Forces 15 137 16 [1,3,0,9,10,14,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41452⟩, step41453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37264 : Forces 15 137 15 [1,3,0,9,10,14,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39862
  decide +kernel

theorem step41454 : Forces 15 137 17 [1,3,0,9,10,0,11,12,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41455 : Forces 15 137 17 [1,3,16,9,10,0,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42335 : Forces 15 137 18 [1,3,0,9,10,16,11,12,6,14,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42336 : Forces 15 137 18 [1,3,17,9,10,16,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42337 : Forces 15 137 18 [1,3,0,9,10,16,11,12,6,14,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41456 : Forces 15 137 17 [1,3,0,9,10,16,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41457 : Forces 15 137 17 [1,3,0,9,10,0,11,12,6,14,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39863 : Forces 15 137 16 [1,3,0,9,10,0,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41455⟩, True.intro⟩, True.intro⟩, step41456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37265 : Forces 15 137 15 [1,3,0,9,10,0,11,12,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39863
  decide +kernel

theorem step37266 : Forces 15 137 15 [1,3,0,9,10,0,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step33023 : Forces 15 137 14 [1,3,0,9,10,0,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37263⟩, True.intro⟩, True.intro⟩, step37264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37265⟩, step37266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24985 : Forces 15 137 13 [1,3,0,9,10,0,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33023
  decide +kernel

theorem step24986 : Forces 15 137 13 [1,3,0,9,10,0,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c731439882c518828c2),(238,p 0x5ad625081e318a1c318818c2),(239,p 0x16b589420318c1c318818c2),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step24987 : Forces 15 137 13 [1,3,0,9,10,0,11,0,6,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e4c9314398834518828c2),(1,p 0x172949264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step14043 : Forces 15 137 12 [1,3,0,9,10,0,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step24982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24983⟩, True.intro⟩, True.intro⟩, step24984⟩, True.intro⟩, step24985⟩, True.intro⟩, step24986⟩, step24987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24988 : Forces 15 137 13 [1,3,0,9,10,0,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24989 : Forces 15 137 13 [1,3,12,9,10,0,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37267 : Forces 15 137 15 [1,3,0,9,10,12,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37268 : Forces 15 137 15 [1,3,14,9,10,12,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37269 : Forces 15 137 15 [1,3,0,9,10,12,14,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step37270 : Forces 15 137 15 [1,3,0,9,10,12,0,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37271 : Forces 15 137 15 [1,3,0,9,10,12,0,11,6,0,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33024 : Forces 15 137 14 [1,3,0,9,10,12,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37269⟩, True.intro⟩, True.intro⟩, step37270⟩, step37271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24990 : Forces 15 137 13 [1,3,0,9,10,12,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33024
  decide +kernel

theorem step37272 : Forces 15 137 15 [1,3,0,9,10,0,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37273 : Forces 15 137 15 [1,3,14,9,10,0,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step41458 : Forces 15 137 17 [1,3,0,9,10,14,12,11,6,0,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step41459 : Forces 15 137 17 [1,3,16,9,10,14,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step41460 : Forces 15 137 17 [1,3,0,9,10,14,12,11,6,16,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step41461 : Forces 15 137 17 [1,3,0,9,10,14,12,11,6,0,16,8,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step39864 : Forces 15 137 16 [1,3,0,9,10,14,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41460⟩, step41461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37274 : Forces 15 137 15 [1,3,0,9,10,14,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39864
  decide +kernel

theorem step41462 : Forces 15 137 17 [1,3,0,9,10,0,12,11,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step41463 : Forces 15 137 17 [1,3,16,9,10,0,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42505 : Forces 15 137 19 [1,3,0,9,10,16,12,11,6,14,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42506 : Forces 15 137 19 [1,3,18,9,10,16,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step42507 : Forces 15 137 19 [1,3,0,9,10,16,12,11,6,14,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42338 : Forces 15 137 18 [1,3,0,9,10,16,12,11,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step42505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41464 : Forces 15 137 17 [1,3,0,9,10,16,12,11,6,14,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step42338
  decide +kernel

theorem step41465 : Forces 15 137 17 [1,3,0,9,10,0,12,11,6,14,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39865 : Forces 15 137 16 [1,3,0,9,10,0,12,11,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step41462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41463⟩, True.intro⟩, True.intro⟩, step41464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37275 : Forces 15 137 15 [1,3,0,9,10,0,12,11,6,14,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39865
  decide +kernel

theorem step37276 : Forces 15 137 15 [1,3,0,9,10,0,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step33025 : Forces 15 137 14 [1,3,0,9,10,0,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37273⟩, True.intro⟩, True.intro⟩, step37274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37275⟩, step37276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24991 : Forces 15 137 13 [1,3,0,9,10,0,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33025
  decide +kernel

theorem step24992 : Forces 15 137 13 [1,3,0,9,10,0,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3a72d4356916b4154c8314398834518828c2),(769,p 0x2d6b1e318c1c318818c2),(1539,p 0x1e318c)] ?_
  decide +kernel

theorem step24993 : Forces 15 137 13 [1,3,0,9,10,0,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d394918a4154c9314418834618830c2),(435,p 0x1d354916a4154c831439882c518828c2),(580,p 0xb94a4933c6314318824418820c2),(725,p 0x1e318c)] ?_
  decide +kernel

theorem step14044 : Forces 15 137 12 [1,3,0,9,10,0,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step24988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24989⟩, True.intro⟩, True.intro⟩, step24990⟩, step24991⟩, True.intro⟩, True.intro⟩, step24992⟩, step24993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14045 : Forces 15 137 12 [1,3,0,9,10,0,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(244,p 0x74e5a872d25d5549314398834618830c2),(122,p 0x74e5a86ad25d54c8314398834518828c2),(488,p 0x74e5a862d25554c731439882c518828c2),(487,p 0xb5ac99e318c1c318818c2),(976,p 0x89e318c)] ?_
  decide +kernel

theorem step14046 : Forces 15 137 12 [1,3,0,9,10,0,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step6076 : Forces 15 137 11 [1,3,0,9,10,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14041⟩, True.intro⟩, True.intro⟩, step14042⟩, step14043⟩, step14044⟩, True.intro⟩, step14045⟩, step14046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
