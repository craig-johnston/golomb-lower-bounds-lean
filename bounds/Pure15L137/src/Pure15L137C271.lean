import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2979 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7250 : Forces 15 137 11 [1,6,9,0,0,0,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7251 : Forces 15 137 11 [1,6,9,10,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 9999 [(96,p 0x1d75d39492e5a0e55320a40e51872883942),(385,p 0x1d75d2d492a520e4cf1ca40c51852882942),(384,p 0x75d5cb524a9483913c62902946),(385,p 0x3aeae5a9254941c89e2948),(192,p 0x3acae52924c841c79a2948)] ?_
  decide +kernel

theorem step16208 : Forces 15 137 12 [1,6,9,0,10,0,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16209 : Forces 15 137 12 [1,6,9,11,10,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16210 : Forces 15 137 12 [1,6,9,0,10,11,4,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16211 : Forces 15 137 12 [1,6,9,0,10,0,4,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step28016 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28017 : Forces 15 137 13 [1,6,9,12,10,0,4,0,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28018 : Forces 15 137 13 [1,6,9,0,10,12,4,0,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step28019 : Forces 15 137 13 [1,6,9,0,10,0,4,12,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step28020 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28021 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16212 : Forces 15 137 12 [1,6,9,0,10,0,4,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step28016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28017⟩, True.intro⟩, step28018⟩, True.intro⟩, step28019⟩, True.intro⟩, True.intro⟩, step28020⟩, step28021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28022 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28023 : Forces 15 137 13 [1,6,9,12,10,0,4,0,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28024 : Forces 15 137 13 [1,6,9,0,10,12,4,0,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step28025 : Forces 15 137 13 [1,6,9,0,10,0,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step28026 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28027 : Forces 15 137 13 [1,6,9,0,10,0,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16213 : Forces 15 137 12 [1,6,9,0,10,0,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28023⟩, True.intro⟩, step28024⟩, True.intro⟩, step28025⟩, True.intro⟩, step28026⟩, True.intro⟩, step28027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16214 : Forces 15 137 12 [1,6,9,0,10,0,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7252 : Forces 15 137 11 [1,6,9,0,10,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16209⟩, True.intro⟩, step16210⟩, True.intro⟩, step16211⟩, True.intro⟩, step16212⟩, step16213⟩, step16214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16215 : Forces 15 137 12 [1,6,9,0,0,10,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e25062278c41852082902),(2,p 0x1d7572d492a4a0e21061e68841842082102),(2,p 0xeaea94a49321071a2108)] ?_
  decide +kernel

theorem step16216 : Forces 15 137 12 [1,6,9,11,0,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(244,p 0xebae9ca4972d0714831320a40e51872883942),(1057,p 0x1d7572d492a4a0e21061e3148),(81,p 0x3abaa52924c841c314a),(163,p 0x75754a524294a)] ?_
  decide +kernel

theorem step16217 : Forces 15 137 12 [1,6,9,0,11,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16218 : Forces 15 137 12 [1,6,9,0,0,10,4,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16219 : Forces 15 137 12 [1,6,9,0,0,10,4,0,8,11,0,0,3,2] [] Required := by
  refine priced 10000 [(104,p 0xeba72d439692e5a0e29062688e41872083902),(417,p 0xeba72d439692e5a0e29062678e41862083102),(312,p 0xeba5ad42d692a4a0e21061e58841842082102),(209,p 0xeae5ad444841c5922106),(416,p 0xe96b5912107162108)] ?_
  decide +kernel

theorem step16220 : Forces 15 137 12 [1,6,9,0,0,10,4,0,8,0,11,0,3,2] [] Required := by
  refine priced 9999 [(452,p 0xe9cc59d39492e5a0e29062678e41862083102),(169,p 0xe9cc5992d492a4a0e25062268841842082102),(509,p 0xe9cc5972d49264a0e21061e58841842082102),(56,p 0x3a73165ca52499083884187922106)] ?_
  decide +kernel

theorem step16221 : Forces 15 137 12 [1,6,9,0,0,10,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7253 : Forces 15 137 11 [1,6,9,0,0,10,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16216⟩, step16217⟩, True.intro⟩, True.intro⟩, step16218⟩, True.intro⟩, step16219⟩, step16220⟩, step16221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7254 : Forces 15 137 11 [1,6,9,0,0,0,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x1d75d2d4916a40b51caa688e41862083102),(1166,p 0x1d7572d4914a40a51c89e58a41842082102),(500,p 0x75754a52479a2108)] ?_
  decide +kernel

theorem step16222 : Forces 15 137 12 [1,6,9,0,0,0,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step16223 : Forces 15 137 12 [1,6,9,11,0,0,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0xeba72d439692e5a0e5511ca40e51862883142),(1111,p 0xeae5ad44c841c7962948)] ?_
  decide +kernel

theorem step28028 : Forces 15 137 13 [1,6,9,0,11,0,4,0,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28029 : Forces 15 137 13 [1,6,9,12,11,0,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28030 : Forces 15 137 13 [1,6,9,0,11,12,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step28031 : Forces 15 137 13 [1,6,9,0,11,0,4,12,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step28032 : Forces 15 137 13 [1,6,9,0,11,0,4,0,8,10,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28033 : Forces 15 137 13 [1,6,9,0,11,0,4,0,8,10,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16224 : Forces 15 137 12 [1,6,9,0,11,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step28028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28029⟩, True.intro⟩, step28030⟩, True.intro⟩, step28031⟩, True.intro⟩, True.intro⟩, step28032⟩, step28033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16225 : Forces 15 137 12 [1,6,9,0,0,11,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step16226 : Forces 15 137 12 [1,6,9,0,0,0,4,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16227 : Forces 15 137 12 [1,6,9,0,0,0,4,0,8,10,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16228 : Forces 15 137 12 [1,6,9,0,0,0,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7255 : Forces 15 137 11 [1,6,9,0,0,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16223⟩, step16224⟩, step16225⟩, True.intro⟩, step16226⟩, True.intro⟩, True.intro⟩, step16227⟩, step16228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7256 : Forces 15 137 11 [1,6,9,0,0,0,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7257 : Forces 15 137 11 [1,6,9,0,0,0,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2980 : Forces 15 137 10 [1,6,9,0,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7251⟩, step7252⟩, step7253⟩, True.intro⟩, step7254⟩, True.intro⟩, step7255⟩, step7256⟩, step7257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2981 : Forces 15 137 10 [1,6,0,9,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(312,p 0x3aeba629254a41c99e39482c518828c2),(313,p 0x3aeb65a9254a41c99e39482c518828c2),(625,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step7258 : Forces 15 137 11 [1,6,0,0,9,0,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16229 : Forces 15 137 12 [1,6,10,0,9,0,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16230 : Forces 15 137 12 [1,6,10,11,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16231 : Forces 15 137 12 [1,6,10,0,9,11,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16232 : Forces 15 137 12 [1,6,10,0,9,0,4,11,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xebad96a48a520528e4c831458a41852082902),(715,p 0xebab96a48a520528e4c831458a41842082102)] ?_
  decide +kernel

theorem step28034 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28035 : Forces 15 137 13 [1,6,10,12,9,0,4,0,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28036 : Forces 15 137 13 [1,6,10,0,9,12,4,0,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step28037 : Forces 15 137 13 [1,6,10,0,9,0,4,12,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step28038 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28039 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16233 : Forces 15 137 12 [1,6,10,0,9,0,4,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step28034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28035⟩, True.intro⟩, step28036⟩, True.intro⟩, step28037⟩, True.intro⟩, True.intro⟩, step28038⟩, step28039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28040 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28041 : Forces 15 137 13 [1,6,10,12,9,0,4,0,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28042 : Forces 15 137 13 [1,6,10,0,9,12,4,0,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step28043 : Forces 15 137 13 [1,6,10,0,9,0,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step28044 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28045 : Forces 15 137 13 [1,6,10,0,9,0,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16234 : Forces 15 137 12 [1,6,10,0,9,0,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28041⟩, True.intro⟩, step28042⟩, True.intro⟩, step28043⟩, True.intro⟩, step28044⟩, True.intro⟩, step28045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16235 : Forces 15 137 12 [1,6,10,0,9,0,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7259 : Forces 15 137 11 [1,6,10,0,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16230⟩, True.intro⟩, step16231⟩, True.intro⟩, step16232⟩, True.intro⟩, step16233⟩, step16234⟩, step16235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7260 : Forces 15 137 11 [1,6,0,10,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1d75d31492e520e4c8314398834518828c2),(172,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7261 : Forces 15 137 11 [1,6,0,0,9,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(460,p 0x1d75d39492e5a0e29061282913c718838c2),(574,p 0xebab94a493250710830b24318818c2),(115,p 0x75d5ca524990838b24318818c2),(115,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7262 : Forces 15 137 11 [1,6,0,0,9,0,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x1d75d2d4916a40a51c992628f2c518828c2),(323,p 0x1d75d2d4914a40a51c990628d2c518828c2),(322,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step16236 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16237 : Forces 15 137 12 [1,6,11,0,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step16238 : Forces 15 137 12 [1,6,0,11,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xeba72d431692e520e4c8314398834518828c2),(527,p 0xeba6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16239 : Forces 15 137 12 [1,6,0,0,9,11,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xeba72d439692e5a0e290612828f3c718838c2),(1,p 0xeba72d439692e520e290612828f34518828c2),(1,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step16240 : Forces 15 137 12 [1,6,0,0,9,0,4,11,8,10,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4316916b40b59ca92628f2c518828c2),(476,p 0x3ae9ab50b5a4990628d2c518828c2),(477,p 0x1d2d6b0e630b1c318818c2)] ?_
  decide +kernel

theorem step16241 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,10,11,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16242 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,10,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a86ad254a41c990628f2c518828c2),(476,p 0x74e5a85ad254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7263 : Forces 15 137 11 [1,6,0,0,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16237⟩, step16238⟩, True.intro⟩, step16239⟩, True.intro⟩, step16240⟩, True.intro⟩, True.intro⟩, step16241⟩, step16242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16243 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28046 : Forces 15 137 13 [1,6,11,0,9,0,4,0,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28047 : Forces 15 137 13 [1,6,11,12,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28048 : Forces 15 137 13 [1,6,11,0,9,12,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(308,p 0x74e62ce9ca4972d0714830941488e41872083902),(44,p 0x74e62ce9ca4972d0714830941478e41852082902),(221,p 0x74e62ce9ca497290712830941478c41852082902),(44,p 0x74e62ce9aa497290712830941478c41852082902),(440,p 0xe9cc5972949264a0e2106162106)] ?_
  decide +kernel

theorem step28049 : Forces 15 137 13 [1,6,11,0,9,0,4,12,8,0,10,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x74e62ce96a48b5205a8e4c931478c41852082902),(290,p 0x74e62ce96a48b520528e4c831468a41852082902),(289,p 0x3a73165cb524529044731458a41842082102),(290,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step28050 : Forces 15 137 13 [1,6,11,0,9,0,4,0,8,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28051 : Forces 15 137 13 [1,6,11,0,9,0,4,0,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step16244 : Forces 15 137 12 [1,6,11,0,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step28046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28047⟩, True.intro⟩, step28048⟩, True.intro⟩, step28049⟩, True.intro⟩, step28050⟩, True.intro⟩, step28051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16245 : Forces 15 137 12 [1,6,0,11,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc59d31492e520e4c8314398834518828c2),(527,p 0xe9cc59d2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16246 : Forces 15 137 12 [1,6,0,0,9,11,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 9999 [(517,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(173,p 0xe9cc5972d492a4a0e250610828f2c418820c2),(57,p 0x74e62cb94a493250710830b24318818c2),(402,p 0x3a73165ca524992838b24318818c2)] ?_
  decide +kernel

theorem step16247 : Forces 15 137 12 [1,6,0,0,9,0,4,11,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(351,p 0xe9cc59d354916a40b51c992628f2c518828c2),(175,p 0xe9cc59b2d4916a40b51c992628f2c518828c2),(263,p 0xe9cc5972d4914a40a51c990628d2c418820c2),(264,p 0x74e62cb96a48a52088e628b2c418820c2),(263,p 0x3a73165ca52488e628b24418820c2)] ?_
  decide +kernel

theorem step16248 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,11,10,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16249 : Forces 15 137 12 [1,6,0,0,9,0,4,0,8,0,10,11,3,2] [] Required := by
  refine priced 10000 [(278,p 0x3a72925cb41c992628f2c518828c2),(555,p 0x3a5a9254941c990628f2c518828c2),(556,p 0x2e52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step7264 : Forces 15 137 11 [1,6,0,0,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16244⟩, step16245⟩, True.intro⟩, step16246⟩, True.intro⟩, step16247⟩, True.intro⟩, step16248⟩, True.intro⟩, step16249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7265 : Forces 15 137 11 [1,6,0,0,9,0,4,0,8,0,0,10,3,2] [] Required := by
  refine priced 10000 [(864,p 0xeba629254a41c990628f2c518828c2),(124,p 0xeae52924c941c78e628b24318818c2),(247,p 0xcaa52924c941c78e628b24318818c2),(246,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2982 : Forces 15 137 10 [1,6,0,0,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7259⟩, step7260⟩, True.intro⟩, step7261⟩, True.intro⟩, step7262⟩, True.intro⟩, step7263⟩, step7264⟩, step7265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7266 : Forces 15 137 11 [1,6,0,0,0,9,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step7267 : Forces 15 137 11 [1,6,10,0,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0x1d75d39492e5a0e29062688e41872083902),(281,p 0x1d75d39492e5a0e29062678e41862083102),(140,p 0x1d7572d492a4a0e25061e58841842082102),(386,p 0x1d7572d49264a0e21061e58841842082102),(71,p 0xeaea94a49321071a2108),(386,p 0xeaea94a4912107162108)] ?_
  decide +kernel

theorem step7268 : Forces 15 137 11 [1,6,0,10,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(185,p 0x1d75d39492e5a0e29062641483c718838c2),(432,p 0x1d75d2d492a520e25061e39482c418820c2),(124,p 0x1d7592d492a520e25061e39482c418820c2),(247,p 0x1d7592d492a4a0e25061e39482c418820c2),(123,p 0x1d7572d492a4a0e25061e39482c418820c2),(185,p 0x3abaa529244841c294a24318818c2)] ?_
  decide +kernel

theorem step7269 : Forces 15 137 11 [1,6,0,0,10,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(460,p 0x1d75d39492e5a0e29061282913c718838c2),(574,p 0xebab94a493250710830b24318818c2),(115,p 0x75d5ca524990838b24318818c2),(115,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7270 : Forces 15 137 11 [1,6,0,0,0,9,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x75d5cb52452903cd24418820c2)] ?_
  decide +kernel

theorem step7271 : Forces 15 137 11 [1,6,0,0,0,9,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(435,p 0x1d74d5a85ad254a41c4a0c3cf2c418820c2),(434,p 0x1d2d6b22420e2c91c318818c2)] ?_
  decide +kernel

theorem step7272 : Forces 15 137 11 [1,6,0,0,0,9,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10004 [(206,p 0x1d398b3a729264b41c5a0c5513c718838c2),(49,p 0x1d398b3a72925cb41c520c4cf3c718838c2),(157,p 0x1d398b3a72925cb41c520c4cf34518828c2),(82,p 0x1d398b365a924c941c4a0c3cf2c418820c2),(617,p 0x1d398b2e5a924c941c420c3cb24418820c2),(82,p 0xe9cc597294926420e3cb24318818c2)] ?_
  decide +kernel

theorem step7273 : Forces 15 137 11 [1,6,0,0,0,9,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 5 7 11 13 13 ?_
  decide +kernel

theorem step2983 : Forces 15 137 10 [1,6,0,0,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7267⟩, step7268⟩, step7269⟩, True.intro⟩, True.intro⟩, step7270⟩, True.intro⟩, step7271⟩, step7272⟩, step7273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2984 : Forces 15 137 10 [1,6,0,0,0,0,4,9,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step7274 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step7275 : Forces 15 137 11 [1,6,10,0,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step7276 : Forces 15 137 11 [1,6,0,10,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d74e5a85ad254a41c99e39482c518828c2),(1,p 0x1d74c5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step16250 : Forces 15 137 12 [1,6,0,0,10,0,4,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16251 : Forces 15 137 12 [1,6,11,0,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step16252 : Forces 15 137 12 [1,6,0,11,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xeba72d431692e520e4c8314398834518828c2),(527,p 0xeba6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16253 : Forces 15 137 12 [1,6,0,0,10,11,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xeba72d439692e5a0e290612828f3c718838c2),(1,p 0xeba72d439692e520e290612828f34518828c2),(1,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step16254 : Forces 15 137 12 [1,6,0,0,10,0,4,11,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4316916b40b59ca92628f2c518828c2),(476,p 0x3ae9ab50b5a4990628d2c518828c2),(477,p 0x1d2d6b0e630b1c318818c2)] ?_
  decide +kernel

theorem step16255 : Forces 15 137 12 [1,6,0,0,10,0,4,0,8,9,11,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873125cb41cb9462913c618830c2),(218,p 0xe9cc58e62873125ca41c990628f34518828c2),(217,p 0xe9cc58e62873125ca41c990628f2c518828c2),(218,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16256 : Forces 15 137 12 [1,6,0,0,10,0,4,0,8,9,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a86ad254a41c990628f2c518828c2),(476,p 0x74e5a85ad254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7277 : Forces 15 137 11 [1,6,0,0,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16251⟩, step16252⟩, True.intro⟩, step16253⟩, True.intro⟩, step16254⟩, True.intro⟩, True.intro⟩, step16255⟩, step16256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7278 : Forces 15 137 11 [1,6,0,0,0,10,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d74e5a872d25cb41c520c4cf3c618830c2),(435,p 0x1d74d5a85ad254a41c4a0c3cf2c418820c2),(434,p 0x1d2d6b22420e2c91c318818c2)] ?_
  decide +kernel

theorem step7279 : Forces 15 137 11 [1,6,0,0,0,0,4,10,8,9,0,0,3,2] [] Required := by
  refine priced 9996 [(31,p 0x1d74e5a872d22d6816b3975513c718838c2),(204,p 0x1d74e5a872d22d6816b3954cf3c518828c2),(541,p 0x75d396a16b49344f2c518828c2),(259,p 0x75d2d6a16b4913cb24418820c2),(55,p 0xe96b58f34924318818c2),(8,p 0xe96b58f2c924318818c2),(188,p 0xe96b58f2c91c318818c2),(47,p 0x18c6)] ?_
  decide +kernel

theorem step7280 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,9,10,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0x1d398b1cc50e624b9683974cf34518828c2),(87,p 0x1d398b1cc50e624b94839344f34518828c2),(431,p 0x1d398b1cc50c624b94839344f34518828c2),(172,p 0x1d398b1cc50c624b94839344f2c518828c2),(86,p 0x1d398b1cc50c624a9483933cd2c418820c2),(431,p 0x631818c6)] ?_
  decide +kernel

theorem step7281 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,9,0,10,3,2] [] Required := by
  refine priced 9997 [(92,p 0xe9cb50e5a4b94839544f34518828c2),(91,p 0xe9cb50d5a4a94839544f2c518828c2),(734,p 0xe9cb50c5a4a94839344f2c518828c2),(459,p 0xb5ac890838f2c91c318818c2),(275,p 0x1121071e59218c6)] ?_
  decide +kernel

theorem step2985 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7275⟩, step7276⟩, step7277⟩, step7278⟩, True.intro⟩, step7279⟩, True.intro⟩, True.intro⟩, step7280⟩, step7281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2986 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 10006 [(69,p 0x3a731674e524b9683954d13c718838c2),(70,p 0x3a731674e524b9683954cf3c618830c2),(417,p 0x3a731674d524b9683934cf34518828c2),(138,p 0x3a73165cb52499283913cb2c418820c2),(487,p 0x3a73165cb52499283913cb24418820c2)] ?_
  decide +kernel

theorem step7282 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7283 : Forces 15 137 11 [1,6,10,0,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step7284 : Forces 15 137 11 [1,6,0,10,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(244,p 0xeba629254a41c9a239482c518828c2),(163,p 0xeba629254a41c99e39482c518828c2),(243,p 0xeba5a9254a41c99e39482c518828c2),(407,p 0xeb25a9254a41c99e39482c418820c2),(163,p 0xeae529254941c89e314824418820c2),(81,p 0xbaa52924c841c79629481c318818c2),(81,p 0xa52842103c529418c6)] ?_
  decide +kernel

theorem step7285 : Forces 15 137 11 [1,6,0,0,10,0,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 10000 [(864,p 0xeba629254a41c990628f2c518828c2),(124,p 0xeae52924c941c78e628b24318818c2),(247,p 0xcaa52924c941c78e628b24318818c2),(246,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7286 : Forces 15 137 11 [1,6,0,0,0,10,4,0,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 11 14 14 ?_
  decide +kernel

theorem step7287 : Forces 15 137 11 [1,6,0,0,0,0,4,10,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 11 14 14 ?_
  decide +kernel

theorem step7288 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,10,0,9,3,2] [] Required := by
  refine priced 9997 [(92,p 0xe9cb50e5a4b94839544f34518828c2),(91,p 0xe9cb50d5a4a94839544f2c518828c2),(734,p 0xe9cb50c5a4a94839344f2c518828c2),(459,p 0xb5ac890838f2c91c318818c2),(275,p 0x1121071e59218c6)] ?_
  decide +kernel

theorem step7289 : Forces 15 137 11 [1,6,0,0,0,0,4,0,8,0,10,9,3,2] [] Required := by
  refine priced 10000 [(157,p 0x74e524b9483934cf2c518828c2),(217,p 0x74d524a94839344f2c418820c2),(571,p 0x64b52499283913cd2c418820c2),(59,p 0x64b524992838f3cd2c418820c2),(236,p 0x5ca524992838f3cb24318818c2),(335,p 0x5ca524992838f3cb1c318818c2),(236,p 0x5ca524992838f2cb1c318818c2)] ?_
  decide +kernel

theorem step2987 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7283⟩, step7284⟩, step7285⟩, step7286⟩, True.intro⟩, step7287⟩, True.intro⟩, step7288⟩, step7289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1651 : Forces 15 137 9 [1,6,0,0,0,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2980⟩, step2981⟩, step2982⟩, step2983⟩, True.intro⟩, step2984⟩, True.intro⟩, step2985⟩, step2986⟩, step2987⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
