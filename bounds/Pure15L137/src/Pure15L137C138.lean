import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5330 : Forces 15 137 11 [1,3,9,0,0,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step5331 : Forces 15 137 11 [1,3,9,10,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abae52924c841c79a2948)] ?_
  decide +kernel

theorem step12122 : Forces 15 137 12 [1,3,9,0,10,0,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step12123 : Forces 15 137 12 [1,3,9,11,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step12124 : Forces 15 137 12 [1,3,9,0,10,11,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0xebae9ca4972d0714830941488e41872083902),(540,p 0xeae529444841c2108),(270,p 0x3ab94a5084202108),(1081,p 0x195ca5284210)] ?_
  decide +kernel

theorem step12125 : Forces 15 137 12 [1,3,9,0,10,0,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xebae96a48b520528e4c831468a41852082902),(930,p 0xebac96a48a520528e4c831458a41852082902),(465,p 0x3abaa52923c63142108),(232,p 0x5ca528318c)] ?_
  decide +kernel

theorem step36562 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,11,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36563 : Forces 15 137 15 [1,3,9,14,10,0,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step39248 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39249 : Forces 15 137 16 [1,3,9,15,10,14,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step41032 : Forces 15 137 17 [1,3,9,0,10,14,6,15,8,11,0,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a078c41852082902),(2,p 0x3ae96b50b5a468841842082102),(2,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step41033 : Forces 15 137 17 [1,3,9,16,10,14,6,15,8,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 10 40 ?_
  decide +kernel

theorem step41034 : Forces 15 137 17 [1,3,9,0,10,14,6,15,8,11,16,0,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step41035 : Forces 15 137 17 [1,3,9,0,10,14,6,15,8,11,0,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39250 : Forces 15 137 16 [1,3,9,0,10,14,6,15,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step41032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41034⟩, step41035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41036 : Forces 15 137 17 [1,3,9,0,10,14,6,0,8,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41037 : Forces 15 137 17 [1,3,9,16,10,14,6,0,8,11,15,0,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step41038 : Forces 15 137 17 [1,3,9,0,10,14,6,16,8,11,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step42214 : Forces 15 137 18 [1,3,9,0,10,14,6,0,8,11,15,16,5,2] [17] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step42215 : Forces 15 137 18 [1,3,9,17,10,14,6,0,8,11,15,16,5,2] [] Required := by
  refine collision 2 5 10 13 36 ?_
  decide +kernel

theorem step42216 : Forces 15 137 18 [1,3,9,0,10,14,6,17,8,11,15,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step41039 : Forces 15 137 17 [1,3,9,0,10,14,6,0,8,11,15,16,5,2] [] Required := by
  refine splitGap ?_ step42214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39251 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step41036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39252 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,11,0,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step36564 : Forces 15 137 15 [1,3,9,0,10,14,6,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step39248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39250⟩, True.intro⟩, True.intro⟩, step39251⟩, step39252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39253 : Forces 15 137 16 [1,3,9,0,10,0,6,14,8,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39254 : Forces 15 137 16 [1,3,9,15,10,0,6,14,8,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step41040 : Forces 15 137 17 [1,3,9,0,10,15,6,14,8,11,0,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a078c41852082902),(2,p 0x3ae96b50b5a468841842082102),(2,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step41041 : Forces 15 137 17 [1,3,9,16,10,15,6,14,8,11,0,0,5,2] [] Required := by
  refine collision 0 5 6 10 39 ?_
  decide +kernel

theorem step41042 : Forces 15 137 17 [1,3,9,0,10,15,6,14,8,11,16,0,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step41043 : Forces 15 137 17 [1,3,9,0,10,15,6,14,8,11,0,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39255 : Forces 15 137 16 [1,3,9,0,10,15,6,14,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step41040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41042⟩, step41043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41044 : Forces 15 137 17 [1,3,9,0,10,0,6,14,8,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41045 : Forces 15 137 17 [1,3,9,16,10,0,6,14,8,11,15,0,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step41046 : Forces 15 137 17 [1,3,9,0,10,16,6,14,8,11,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step41047 : Forces 15 137 17 [1,3,9,0,10,0,6,14,8,11,15,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step39256 : Forces 15 137 16 [1,3,9,0,10,0,6,14,8,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step41044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41045⟩, True.intro⟩, step41046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39257 : Forces 15 137 16 [1,3,9,0,10,0,6,14,8,11,0,15,5,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step36565 : Forces 15 137 15 [1,3,9,0,10,0,6,14,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step39253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39254⟩, True.intro⟩, step39255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39256⟩, step39257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39258 : Forces 15 137 16 [1,3,9,0,10,0,6,0,8,11,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39259 : Forces 15 137 16 [1,3,9,15,10,0,6,0,8,11,14,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step39260 : Forces 15 137 16 [1,3,9,0,10,15,6,0,8,11,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step41048 : Forces 15 137 17 [1,3,9,0,10,0,6,15,8,11,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41049 : Forces 15 137 17 [1,3,9,16,10,0,6,15,8,11,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step42217 : Forces 15 137 18 [1,3,9,0,10,16,6,15,8,11,14,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42218 : Forces 15 137 18 [1,3,9,17,10,16,6,15,8,11,14,0,5,2] [] Required := by
  refine collision 0 5 6 10 40 ?_
  decide +kernel

theorem step42219 : Forces 15 137 18 [1,3,9,0,10,16,6,15,8,11,14,17,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step41050 : Forces 15 137 17 [1,3,9,0,10,16,6,15,8,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step42217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41051 : Forces 15 137 17 [1,3,9,0,10,0,6,15,8,11,14,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39261 : Forces 15 137 16 [1,3,9,0,10,0,6,15,8,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step41048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41049⟩, True.intro⟩, step41050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41052 : Forces 15 137 17 [1,3,9,0,10,0,6,0,8,11,14,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step41053 : Forces 15 137 17 [1,3,9,16,10,0,6,0,8,11,14,15,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step41054 : Forces 15 137 17 [1,3,9,0,10,16,6,0,8,11,14,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step41055 : Forces 15 137 17 [1,3,9,0,10,0,6,16,8,11,14,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step39262 : Forces 15 137 16 [1,3,9,0,10,0,6,0,8,11,14,15,5,2] [] Required := by
  refine splitGap ?_ step41052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41053⟩, True.intro⟩, step41054⟩, True.intro⟩, step41055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36566 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step39258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39259⟩, True.intro⟩, step39260⟩, True.intro⟩, step39261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36567 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,11,0,14,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step31302 : Forces 15 137 14 [1,3,9,0,10,0,6,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step36562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36563⟩, True.intro⟩, step36564⟩, True.intro⟩, step36565⟩, True.intro⟩, True.intro⟩, step36566⟩, step36567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22303 : Forces 15 137 13 [1,3,9,0,10,0,6,0,8,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31302
  decide +kernel

theorem step12126 : Forces 15 137 12 [1,3,9,0,10,0,6,0,8,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22303
  decide +kernel

theorem step36568 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step36569 : Forces 15 137 15 [1,3,9,14,10,0,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39263 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39264 : Forces 15 137 16 [1,3,9,15,10,14,6,0,8,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step39265 : Forces 15 137 16 [1,3,9,0,10,14,6,15,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52058a41842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step41056 : Forces 15 137 17 [1,3,9,0,10,14,6,0,8,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41057 : Forces 15 137 17 [1,3,9,16,10,14,6,0,8,15,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step41058 : Forces 15 137 17 [1,3,9,0,10,14,6,16,8,15,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step41059 : Forces 15 137 17 [1,3,9,0,10,14,6,0,8,15,11,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step39266 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step41056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39267 : Forces 15 137 16 [1,3,9,0,10,14,6,0,8,0,11,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step36570 : Forces 15 137 15 [1,3,9,0,10,14,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39265⟩, True.intro⟩, step39266⟩, True.intro⟩, step39267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36571 : Forces 15 137 15 [1,3,9,0,10,0,6,14,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a73165cb524529044731458a41842082102),(1666,p 0xa528318c)] ?_
  decide +kernel

theorem step39268 : Forces 15 137 16 [1,3,9,0,10,0,6,0,8,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39269 : Forces 15 137 16 [1,3,9,15,10,0,6,0,8,14,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step39270 : Forces 15 137 16 [1,3,9,0,10,15,6,0,8,14,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step39271 : Forces 15 137 16 [1,3,9,0,10,0,6,15,8,14,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a731644731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step39272 : Forces 15 137 16 [1,3,9,0,10,0,6,0,8,14,11,15,5,2] [] Required := by
  refine collision 8 10 11 14 22 ?_
  decide +kernel

theorem step36572 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step39268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39269⟩, True.intro⟩, step39270⟩, True.intro⟩, step39271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36573 : Forces 15 137 15 [1,3,9,0,10,0,6,0,8,0,11,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step31303 : Forces 15 137 14 [1,3,9,0,10,0,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36569⟩, True.intro⟩, step36570⟩, True.intro⟩, step36571⟩, True.intro⟩, step36572⟩, True.intro⟩, step36573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22304 : Forces 15 137 13 [1,3,9,0,10,0,6,0,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31303
  decide +kernel

theorem step12127 : Forces 15 137 12 [1,3,9,0,10,0,6,0,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22304
  decide +kernel

theorem step12128 : Forces 15 137 12 [1,3,9,0,10,0,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7572d49264a0e3c731458a41842082102),(666,p 0x7572949264a0e3c731458841842082102),(1000,p 0x5d5294926420e3c63142108),(1667,p 0x5d529491084063182108)] ?_
  decide +kernel

theorem step5332 : Forces 15 137 11 [1,3,9,0,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12123⟩, True.intro⟩, step12124⟩, True.intro⟩, step12125⟩, True.intro⟩, step12126⟩, step12127⟩, step12128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5333 : Forces 15 137 11 [1,3,9,0,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52942108162108)] ?_
  decide +kernel

theorem step5334 : Forces 15 137 11 [1,3,9,0,0,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195ca5286962108)] ?_
  decide +kernel

theorem step12129 : Forces 15 137 12 [1,3,9,0,0,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step12130 : Forces 15 137 12 [1,3,9,11,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step36574 : Forces 15 137 15 [1,3,9,0,11,0,6,0,8,10,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step36575 : Forces 15 137 15 [1,3,9,14,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xeba5ad42d692a4a0e4473143188)] ?_
  decide +kernel

theorem step39273 : Forces 15 137 16 [1,3,9,0,11,14,6,0,8,10,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x75d396a18b497290712830841478c41852082902),(2,p 0x3ae96b50b5a4a92838841868841842082102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39274 : Forces 15 137 16 [1,3,9,15,11,14,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d74b5a85ad254941c420c)] ?_
  decide +kernel

theorem step41060 : Forces 15 137 17 [1,3,9,0,11,14,6,15,8,10,0,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a078c41852082902),(2,p 0x3ae96b50b5a468841842082102),(2,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step41061 : Forces 15 137 17 [1,3,9,16,11,14,6,15,8,10,0,0,5,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step42220 : Forces 15 137 18 [1,3,9,0,11,14,6,15,8,10,16,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42221 : Forces 15 137 18 [1,3,9,17,11,14,6,15,8,10,16,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step42222 : Forces 15 137 18 [1,3,9,0,11,14,6,15,8,10,16,17,5,2] [] Required := by
  refine collision 7 10 10 12 33 ?_
  decide +kernel

theorem step41062 : Forces 15 137 17 [1,3,9,0,11,14,6,15,8,10,16,0,5,2] [] Required := by
  refine splitGap ?_ step42220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41063 : Forces 15 137 17 [1,3,9,0,11,14,6,15,8,10,0,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39275 : Forces 15 137 16 [1,3,9,0,11,14,6,15,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step41060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41062⟩, step41063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39276 : Forces 15 137 16 [1,3,9,0,11,14,6,0,8,10,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step39277 : Forces 15 137 16 [1,3,9,0,11,14,6,0,8,10,0,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step36576 : Forces 15 137 15 [1,3,9,0,11,14,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step39273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39275⟩, True.intro⟩, True.intro⟩, step39276⟩, step39277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39278 : Forces 15 137 16 [1,3,9,0,11,0,6,14,8,10,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39279 : Forces 15 137 16 [1,3,9,15,11,0,6,14,8,10,0,0,5,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step39280 : Forces 15 137 16 [1,3,9,0,11,15,6,14,8,10,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step41064 : Forces 15 137 17 [1,3,9,0,11,0,6,14,8,10,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41065 : Forces 15 137 17 [1,3,9,16,11,0,6,14,8,10,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step41066 : Forces 15 137 17 [1,3,9,0,11,16,6,14,8,10,15,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step41067 : Forces 15 137 17 [1,3,9,0,11,0,6,14,8,10,15,16,5,2] [] Required := by
  refine collision 6 10 10 14 38 ?_
  decide +kernel

theorem step39281 : Forces 15 137 16 [1,3,9,0,11,0,6,14,8,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step41064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41065⟩, True.intro⟩, step41066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39282 : Forces 15 137 16 [1,3,9,0,11,0,6,14,8,10,0,15,5,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step36577 : Forces 15 137 15 [1,3,9,0,11,0,6,14,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step39278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39279⟩, True.intro⟩, step39280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39281⟩, step39282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39283 : Forces 15 137 16 [1,3,9,0,11,0,6,0,8,10,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step39284 : Forces 15 137 16 [1,3,9,15,11,0,6,0,8,10,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step39285 : Forces 15 137 16 [1,3,9,0,11,15,6,0,8,10,14,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step41068 : Forces 15 137 17 [1,3,9,0,11,0,6,15,8,10,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step41069 : Forces 15 137 17 [1,3,9,16,11,0,6,15,8,10,14,0,5,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step41070 : Forces 15 137 17 [1,3,9,0,11,16,6,15,8,10,14,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step41071 : Forces 15 137 17 [1,3,9,0,11,0,6,15,8,10,14,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step39286 : Forces 15 137 16 [1,3,9,0,11,0,6,15,8,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step41068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41069⟩, True.intro⟩, step41070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41072 : Forces 15 137 17 [1,3,9,0,11,0,6,0,8,10,14,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step41073 : Forces 15 137 17 [1,3,9,16,11,0,6,0,8,10,14,15,5,2] [] Required := by
  refine collision 2 5 10 14 36 ?_
  decide +kernel

theorem step41074 : Forces 15 137 17 [1,3,9,0,11,16,6,0,8,10,14,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step41075 : Forces 15 137 17 [1,3,9,0,11,0,6,16,8,10,14,15,5,2] [] Required := by
  refine collision 6 8 11 14 22 ?_
  decide +kernel

theorem step39287 : Forces 15 137 16 [1,3,9,0,11,0,6,0,8,10,14,15,5,2] [] Required := by
  refine splitGap ?_ step41072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41073⟩, True.intro⟩, step41074⟩, True.intro⟩, step41075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36578 : Forces 15 137 15 [1,3,9,0,11,0,6,0,8,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step39283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39284⟩, True.intro⟩, step39285⟩, True.intro⟩, step39286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36579 : Forces 15 137 15 [1,3,9,0,11,0,6,0,8,10,0,14,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a6ad42d692a520e44731458a41852082902),(834,p 0xb5ac89083873182108),(1666,p 0x2d6b1084073182108),(834,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step31304 : Forces 15 137 14 [1,3,9,0,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step36574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36575⟩, True.intro⟩, step36576⟩, True.intro⟩, step36577⟩, True.intro⟩, True.intro⟩, step36578⟩, step36579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22305 : Forces 15 137 13 [1,3,9,0,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step31304
  decide +kernel

theorem step12131 : Forces 15 137 12 [1,3,9,0,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step22305
  decide +kernel

theorem step12132 : Forces 15 137 12 [1,3,9,0,0,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step12133 : Forces 15 137 12 [1,3,9,0,0,0,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac6962108)] ?_
  decide +kernel

theorem step12134 : Forces 15 137 12 [1,3,9,0,0,0,6,0,8,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e62863125ca41c99e68a41852082902),(1,p 0x84206962108),(1,p 0x1a294a),(1,p 0x318c)] ?_
  decide +kernel

theorem step12135 : Forces 15 137 12 [1,3,9,0,0,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5335 : Forces 15 137 11 [1,3,9,0,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12130⟩, step12131⟩, step12132⟩, True.intro⟩, step12133⟩, True.intro⟩, True.intro⟩, step12134⟩, step12135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5336 : Forces 15 137 11 [1,3,9,0,0,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9254941c89e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step5337 : Forces 15 137 11 [1,3,9,0,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step2401 : Forces 15 137 10 [1,3,9,0,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5331⟩, step5332⟩, step5333⟩, True.intro⟩, step5334⟩, True.intro⟩, step5335⟩, step5336⟩, step5337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5338 : Forces 15 137 11 [1,3,0,9,0,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5339 : Forces 15 137 11 [1,3,10,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abae52924c841c79a2948)] ?_
  decide +kernel

theorem step5340 : Forces 15 137 11 [1,3,0,9,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d75d2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12136 : Forces 15 137 12 [1,3,0,9,0,10,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12137 : Forces 15 137 12 [1,3,11,9,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step12138 : Forces 15 137 12 [1,3,0,9,11,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step12139 : Forces 15 137 12 [1,3,0,9,0,10,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xebae9ca48c5205a8e29462a49483c718838c2),(1111,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step22306 : Forces 15 137 13 [1,3,0,9,0,10,6,0,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22307 : Forces 15 137 13 [1,3,12,9,0,10,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22308 : Forces 15 137 13 [1,3,0,9,12,10,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22309 : Forces 15 137 13 [1,3,0,9,0,10,6,12,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22310 : Forces 15 137 13 [1,3,0,9,0,10,6,0,8,11,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22311 : Forces 15 137 13 [1,3,0,9,0,10,6,0,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12140 : Forces 15 137 12 [1,3,0,9,0,10,6,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22307⟩, True.intro⟩, step22308⟩, True.intro⟩, True.intro⟩, step22309⟩, True.intro⟩, True.intro⟩, step22310⟩, step22311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12141 : Forces 15 137 12 [1,3,0,9,0,10,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xe9cc59d39492e5a0e29062641483c618830c2),(1,p 0xe9cc59d31492a520e25061e39482c518828c2),(3,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12142 : Forces 15 137 12 [1,3,0,9,0,10,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5341 : Forces 15 137 11 [1,3,0,9,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12137⟩, True.intro⟩, step12138⟩, True.intro⟩, True.intro⟩, step12139⟩, True.intro⟩, step12140⟩, step12141⟩, step12142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5342 : Forces 15 137 11 [1,3,0,9,0,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(313,p 0x1d75d314916a40a51c9a239482c518828c2),(312,p 0x1d7592d4914a40a51c9a239482c518828c2),(625,p 0x1d7592d4914a40a51c99e31482c418820c2)] ?_
  decide +kernel

theorem step12143 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12144 : Forces 15 137 12 [1,3,11,9,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step12145 : Forces 15 137 12 [1,3,0,9,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step22312 : Forces 15 137 13 [1,3,0,9,0,11,6,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22313 : Forces 15 137 13 [1,3,12,9,0,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d396a1cb4972d071483111ca40e51862883142),(1111,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step22314 : Forces 15 137 13 [1,3,0,9,12,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22315 : Forces 15 137 13 [1,3,0,9,0,11,6,12,8,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22316 : Forces 15 137 13 [1,3,0,9,0,11,6,0,8,10,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22317 : Forces 15 137 13 [1,3,0,9,0,11,6,0,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12146 : Forces 15 137 12 [1,3,0,9,0,11,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22313⟩, True.intro⟩, step22314⟩, True.intro⟩, True.intro⟩, step22315⟩, True.intro⟩, True.intro⟩, step22316⟩, step22317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12147 : Forces 15 137 12 [1,3,0,9,0,0,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a18b48b5a0aa239482c518828c2),(1,p 0x3ae9ab50b5a49a239482c518828c2),(1,p 0x1d64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step12148 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,10,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e62873125cb41caa239483c618830c2),(1,p 0xe9cc58e62863125ca41c99e39482c518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step12149 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5343 : Forces 15 137 11 [1,3,0,9,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12144⟩, True.intro⟩, step12145⟩, step12146⟩, True.intro⟩, step12147⟩, True.intro⟩, True.intro⟩, step12148⟩, step12149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5344 : Forces 15 137 11 [1,3,0,9,0,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1d398b3a72925cb41caa641483c718838c2),(334,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(111,p 0x1d398b325a9254a41c99e39482c518828c2),(444,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12150 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12151 : Forces 15 137 12 [1,3,11,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step12152 : Forces 15 137 12 [1,3,0,9,11,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12153 : Forces 15 137 12 [1,3,0,9,0,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step12154 : Forces 15 137 12 [1,3,0,9,0,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22318 : Forces 15 137 13 [1,3,0,9,0,0,6,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22319 : Forces 15 137 13 [1,3,12,9,0,0,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22320 : Forces 15 137 13 [1,3,0,9,12,0,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31305 : Forces 15 137 14 [1,3,0,9,0,12,6,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31306 : Forces 15 137 14 [1,3,13,9,0,12,6,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31307 : Forces 15 137 14 [1,3,0,9,13,12,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 9998 [(145,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(580,p 0xe9cb50c5a4a948389418420a2c518828c2),(289,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31308 : Forces 15 137 14 [1,3,0,9,0,12,6,13,8,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31309 : Forces 15 137 14 [1,3,0,9,0,12,6,0,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22321 : Forces 15 137 13 [1,3,0,9,0,12,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step31305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31306⟩, True.intro⟩, step31307⟩, True.intro⟩, True.intro⟩, step31308⟩, True.intro⟩, True.intro⟩, step31309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31310 : Forces 15 137 14 [1,3,0,9,0,0,6,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step31311 : Forces 15 137 14 [1,3,13,9,0,0,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31312 : Forces 15 137 14 [1,3,0,9,13,0,6,12,8,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step31313 : Forces 15 137 14 [1,3,0,9,0,13,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step31314 : Forces 15 137 14 [1,3,0,9,0,0,6,12,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step22322 : Forces 15 137 13 [1,3,0,9,0,0,6,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step31310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31311⟩, True.intro⟩, step31312⟩, step31313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22323 : Forces 15 137 13 [1,3,0,9,0,0,6,0,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12155 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step22318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22319⟩, True.intro⟩, step22320⟩, step22321⟩, True.intro⟩, step22322⟩, True.intro⟩, True.intro⟩, step22323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12156 : Forces 15 137 12 [1,3,0,9,0,0,6,0,8,0,11,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a6a925ca41c9a239482c518828c2),(833,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step5345 : Forces 15 137 11 [1,3,0,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12151⟩, True.intro⟩, step12152⟩, step12153⟩, True.intro⟩, step12154⟩, True.intro⟩, step12155⟩, step12156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2402 : Forces 15 137 10 [1,3,0,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5339⟩, True.intro⟩, step5340⟩, step5341⟩, True.intro⟩, step5342⟩, True.intro⟩, step5343⟩, step5344⟩, step5345⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
