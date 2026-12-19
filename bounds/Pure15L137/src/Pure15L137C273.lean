import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1093 : Forces 15 137 8 [1,0,6,0,0,0,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb2b94839344f1883162882),(2,p 0xebabaea9283913cd1083122082),(2,p 0x3abaaaa6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2997 : Forces 15 137 10 [1,7,6,0,0,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c9a278c41852082902),(2,p 0x75d5d754941c89e68841842082102),(2,p 0x7575554c841c79a2108)] ?_
  decide +kernel

theorem step2998 : Forces 15 137 10 [1,7,6,9,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4d11ca40c51852882942),(2,p 0x75d5d754941c89e3148),(2,p 0x1d5d555321071e314a)] ?_
  decide +kernel

theorem step7322 : Forces 15 137 11 [1,7,6,0,9,0,4,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step7323 : Forces 15 137 11 [1,7,6,10,9,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c99062873103186),(2,p 0x3aeaebaa4a0e4473143188),(2,p 0x1d5d555321071e318a)] ?_
  decide +kernel

theorem step7324 : Forces 15 137 11 [1,7,6,0,9,10,4,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step7325 : Forces 15 137 11 [1,7,6,0,9,0,4,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step16299 : Forces 15 137 12 [1,7,6,0,9,0,4,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16300 : Forces 15 137 12 [1,7,6,11,9,0,4,0,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16301 : Forces 15 137 12 [1,7,6,0,9,11,4,0,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16302 : Forces 15 137 12 [1,7,6,0,9,0,4,11,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xebad96a48a520528e4c831458a41852082902),(715,p 0xebab96a48a520528e4c831458a41842082102)] ?_
  decide +kernel

theorem step28070 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28071 : Forces 15 137 13 [1,7,6,12,9,0,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step28072 : Forces 15 137 13 [1,7,6,0,9,12,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step28073 : Forces 15 137 13 [1,7,6,0,9,0,4,12,10,11,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28074 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28075 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,11,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3a72d42d692a520e44731468a41852082902),(333,p 0x1d2d6a264a0e3c731458a41842082102),(2000,p 0xb5ac89083873182108),(333,p 0xb5ac398c)] ?_
  decide +kernel

theorem step16303 : Forces 15 137 12 [1,7,6,0,9,0,4,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step28070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28071⟩, True.intro⟩, step28072⟩, True.intro⟩, step28073⟩, True.intro⟩, True.intro⟩, step28074⟩, step28075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28076 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28077 : Forces 15 137 13 [1,7,6,12,9,0,4,0,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step28078 : Forces 15 137 13 [1,7,6,0,9,12,4,0,10,0,11,0,3,2] [] Required := by
  refine priced 9996 [(450,p 0x74e62ce9ca4972d0714830941478e41862083102),(721,p 0x3a73165cb524992838841858841842082102),(90,p 0x398c2e52924c941c2108),(90,p 0x294a22420e)] ?_
  decide +kernel

theorem step28079 : Forces 15 137 13 [1,7,6,0,9,0,4,12,10,0,11,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x74e62ce96a48b5205a8e4c931478c41852082902),(290,p 0x74e62ce96a48b520528e4c831468a41852082902),(289,p 0x3a73165cb524529044731458a41842082102),(290,p 0x74e62cb94a4911cc5162106)] ?_
  decide +kernel

theorem step28080 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,12,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28081 : Forces 15 137 13 [1,7,6,0,9,0,4,0,10,0,11,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step16304 : Forces 15 137 12 [1,7,6,0,9,0,4,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28077⟩, True.intro⟩, step28078⟩, True.intro⟩, step28079⟩, True.intro⟩, step28080⟩, True.intro⟩, step28081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16305 : Forces 15 137 12 [1,7,6,0,9,0,4,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7326 : Forces 15 137 11 [1,7,6,0,9,0,4,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16300⟩, True.intro⟩, step16301⟩, True.intro⟩, step16302⟩, True.intro⟩, step16303⟩, step16304⟩, step16305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16306 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16307 : Forces 15 137 12 [1,7,6,11,9,0,4,0,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16308 : Forces 15 137 12 [1,7,6,0,9,11,4,0,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16309 : Forces 15 137 12 [1,7,6,0,9,0,4,11,0,10,0,0,3,2] [] Required := by
  refine priced 10002 [(164,p 0xeba72d464b4a05a4e54931478a41852082902),(820,p 0xeba72d45ca4a0524e4c831468a41852082902),(327,p 0x3ab96b51525281293911cc5162106)] ?_
  decide +kernel

theorem step28082 : Forces 15 137 13 [1,7,6,0,9,0,4,0,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28083 : Forces 15 137 13 [1,7,6,12,9,0,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step28084 : Forces 15 137 13 [1,7,6,0,9,12,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step28085 : Forces 15 137 13 [1,7,6,0,9,0,4,12,11,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28086 : Forces 15 137 13 [1,7,6,0,9,0,4,0,11,10,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28087 : Forces 15 137 13 [1,7,6,0,9,0,4,0,11,10,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3a72d42d692a520e44731468a41852082902),(333,p 0x1d2d6a264a0e3c731458a41842082102),(2000,p 0xb5ac89083873182108),(333,p 0xb5ac398c)] ?_
  decide +kernel

theorem step16310 : Forces 15 137 12 [1,7,6,0,9,0,4,0,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step28082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28083⟩, True.intro⟩, step28084⟩, True.intro⟩, step28085⟩, True.intro⟩, True.intro⟩, step28086⟩, step28087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16311 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,10,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16312 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7327 : Forces 15 137 11 [1,7,6,0,9,0,4,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16307⟩, True.intro⟩, step16308⟩, True.intro⟩, step16309⟩, step16310⟩, True.intro⟩, step16311⟩, step16312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16313 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step16314 : Forces 15 137 12 [1,7,6,11,9,0,4,0,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step16315 : Forces 15 137 12 [1,7,6,0,9,11,4,0,0,0,10,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d7572d0714830941478e41872083902),(1,p 0xe9cc59d5d5290712830841478c41852082902),(1,p 0x74e62cbaa992838841858a41842082102),(6,p 0xc630aa64210)] ?_
  decide +kernel

theorem step16316 : Forces 15 137 12 [1,7,6,0,9,0,4,11,0,0,10,0,3,2] [] Required := by
  refine priced 10003 [(482,p 0xe9cc59d5cb4a0524e4c931478c41852082902),(422,p 0xe9cc59d5cb4a0524e4c831468a41852082902),(301,p 0x3a73165d5252812938f1cc5162106),(60,p 0x18c61525291a318a)] ?_
  decide +kernel

theorem step16317 : Forces 15 137 12 [1,7,6,0,9,0,4,0,11,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xe9cc59d39492e5a0e4c931478e41852082902),(833,p 0xe9cc5972d49264a0e44731458a41842082102),(833,p 0x14a508420318c)] ?_
  decide +kernel

theorem step16318 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,11,10,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16319 : Forces 15 137 12 [1,7,6,0,9,0,4,0,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7328 : Forces 15 137 11 [1,7,6,0,9,0,4,0,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16314⟩, True.intro⟩, step16315⟩, True.intro⟩, step16316⟩, step16317⟩, step16318⟩, True.intro⟩, step16319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7329 : Forces 15 137 11 [1,7,6,0,9,0,4,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step2999 : Forces 15 137 10 [1,7,6,0,9,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7323⟩, True.intro⟩, step7324⟩, True.intro⟩, step7325⟩, step7326⟩, step7327⟩, step7328⟩, step7329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3000 : Forces 15 137 10 [1,7,6,0,0,9,4,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step3001 : Forces 15 137 10 [1,7,6,0,0,0,4,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step7330 : Forces 15 137 11 [1,7,6,0,0,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7331 : Forces 15 137 11 [1,7,6,10,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4d11ca40c51852882942),(2,p 0x3aeae5a9254941c89e3148),(2,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step16320 : Forces 15 137 12 [1,7,6,0,10,0,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16321 : Forces 15 137 12 [1,7,6,11,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step16322 : Forces 15 137 12 [1,7,6,0,10,11,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(482,p 0xebae9ca4972d0714830941478e41872083902),(301,p 0x75d5cb524992838841858841842082102),(60,p 0x3acaa52924c841c2108),(663,p 0x3abaa52924c841c2108),(60,p 0xeaea94a4884202108)] ?_
  decide +kernel

theorem step16323 : Forces 15 137 12 [1,7,6,0,10,0,4,11,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xebad96a48a520528e4c831458a41852082902),(715,p 0xebab96a48a520528e4c831458a41842082102)] ?_
  decide +kernel

theorem step28088 : Forces 15 137 13 [1,7,6,0,10,0,4,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28089 : Forces 15 137 13 [1,7,6,12,10,0,4,0,9,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28090 : Forces 15 137 13 [1,7,6,0,10,12,4,0,9,11,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step28091 : Forces 15 137 13 [1,7,6,0,10,0,4,12,9,11,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28092 : Forces 15 137 13 [1,7,6,0,10,0,4,0,9,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28093 : Forces 15 137 13 [1,7,6,0,10,0,4,0,9,11,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3a72d42d692a520e44731468a41852082902),(333,p 0x1d2d6a264a0e3c731458a41842082102),(2000,p 0xb5ac89083873182108),(333,p 0xb5ac398c)] ?_
  decide +kernel

theorem step16324 : Forces 15 137 12 [1,7,6,0,10,0,4,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step28088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28089⟩, True.intro⟩, step28090⟩, True.intro⟩, step28091⟩, True.intro⟩, True.intro⟩, step28092⟩, step28093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16325 : Forces 15 137 12 [1,7,6,0,10,0,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d39492e5a0e54931478e41862083102),(1,p 0xe9cc59d35492e5a0e4c931478c41852082902),(1,p 0xe9cc5972d492a4a0e44731458a41842082102),(2,p 0xe9cc5972d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step16326 : Forces 15 137 12 [1,7,6,0,10,0,4,0,9,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7332 : Forces 15 137 11 [1,7,6,0,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16321⟩, True.intro⟩, step16322⟩, True.intro⟩, step16323⟩, True.intro⟩, step16324⟩, step16325⟩, step16326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7333 : Forces 15 137 11 [1,7,6,0,0,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step7334 : Forces 15 137 11 [1,7,6,0,0,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step7335 : Forces 15 137 11 [1,7,6,0,0,0,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x1d74e5a872d25cb41caa678e41862083102),(741,p 0x1d74b5a85ad254941c89e58a41842082102),(370,p 0x3a5ad644841c7962108)] ?_
  decide +kernel

theorem step7336 : Forces 15 137 11 [1,7,6,0,0,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7337 : Forces 15 137 11 [1,7,6,0,0,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3002 : Forces 15 137 10 [1,7,6,0,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7331⟩, step7332⟩, step7333⟩, True.intro⟩, step7334⟩, True.intro⟩, step7335⟩, step7336⟩, step7337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7338 : Forces 15 137 11 [1,7,6,0,0,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a278c41852082902),(2,p 0x3ae96b51754941c89e68841842082102),(2,p 0xe96b5954c841c79a2108)] ?_
  decide +kernel

theorem step7339 : Forces 15 137 11 [1,7,6,10,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4d11ca40c51852882942),(2,p 0x3ae96b51754941c89e3148),(2,p 0x3a5ad655321071e314a)] ?_
  decide +kernel

theorem step16327 : Forces 15 137 12 [1,7,6,0,10,0,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16328 : Forces 15 137 12 [1,7,6,11,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16329 : Forces 15 137 12 [1,7,6,0,10,11,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step16330 : Forces 15 137 12 [1,7,6,0,10,0,4,11,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(164,p 0xeba72d464b4a05a4e54931478a41852082902),(820,p 0xeba72d45ca4a0524e4c831468a41852082902),(327,p 0x3ab96b51525281293911cc5162106)] ?_
  decide +kernel

theorem step28094 : Forces 15 137 13 [1,7,6,0,10,0,4,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28095 : Forces 15 137 13 [1,7,6,12,10,0,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28096 : Forces 15 137 13 [1,7,6,0,10,12,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step28097 : Forces 15 137 13 [1,7,6,0,10,0,4,12,11,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28098 : Forces 15 137 13 [1,7,6,0,10,0,4,0,11,9,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28099 : Forces 15 137 13 [1,7,6,0,10,0,4,0,11,9,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3a72d42d692a520e44731468a41852082902),(333,p 0x1d2d6a264a0e3c731458a41842082102),(2000,p 0xb5ac89083873182108),(333,p 0xb5ac398c)] ?_
  decide +kernel

theorem step16331 : Forces 15 137 12 [1,7,6,0,10,0,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step28094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28095⟩, True.intro⟩, step28096⟩, True.intro⟩, step28097⟩, True.intro⟩, True.intro⟩, step28098⟩, step28099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16332 : Forces 15 137 12 [1,7,6,0,10,0,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16333 : Forces 15 137 12 [1,7,6,0,10,0,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7340 : Forces 15 137 11 [1,7,6,0,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16328⟩, True.intro⟩, step16329⟩, True.intro⟩, step16330⟩, step16331⟩, True.intro⟩, step16332⟩, step16333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7341 : Forces 15 137 11 [1,7,6,0,0,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step7342 : Forces 15 137 11 [1,7,6,0,0,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step16334 : Forces 15 137 12 [1,7,6,0,0,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step16335 : Forces 15 137 12 [1,7,6,11,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0xeba72d439692e5a0e5511ca40e51862883142),(1111,p 0xeae5ad44c841c7962948)] ?_
  decide +kernel

theorem step28100 : Forces 15 137 13 [1,7,6,0,11,0,4,0,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28101 : Forces 15 137 13 [1,7,6,12,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28102 : Forces 15 137 13 [1,7,6,0,11,12,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step28103 : Forces 15 137 13 [1,7,6,0,11,0,4,12,10,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3ae9cb50b5a45ad04c831478a41852082902),(1,p 0x1d74d5a85ad24c831468a41852082902),(1,p 0xeae5ad43c63142108)] ?_
  decide +kernel

theorem step28104 : Forces 15 137 13 [1,7,6,0,11,0,4,0,10,9,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28105 : Forces 15 137 13 [1,7,6,0,11,0,4,0,10,9,0,12,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3a72d42d692a520e44731468a41852082902),(333,p 0x1d2d6a264a0e3c731458a41842082102),(2000,p 0xb5ac89083873182108),(333,p 0xb5ac398c)] ?_
  decide +kernel

theorem step16336 : Forces 15 137 12 [1,7,6,0,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step28100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28101⟩, True.intro⟩, step28102⟩, True.intro⟩, step28103⟩, True.intro⟩, True.intro⟩, step28104⟩, step28105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16337 : Forces 15 137 12 [1,7,6,0,0,11,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 10000 [(104,p 0xeba72d439692e5a0e29062688e41872083902),(417,p 0xeba72d439692e5a0e29062678e41862083102),(312,p 0xeba5ad42d692a4a0e21061e58841842082102),(209,p 0xeae5ad444841c5922106),(416,p 0xe96b5912107162108)] ?_
  decide +kernel

theorem step16338 : Forces 15 137 12 [1,7,6,0,0,0,4,11,10,9,0,0,3,2] [] Required := by
  refine priced 10002 [(84,p 0xeba72d4396916b40b59caa678e41872083902),(243,p 0xeba72d4396916b40b59caa678e41862083102),(48,p 0x75d396a18b48b5a09a278c41852082902),(48,p 0x3ae98b50b5a49a268a41852082902),(192,p 0x3ae98b50b5a48a258a41852082902),(391,p 0x3ae98b50b5a489e58a41842082102),(63,p 0x1d2d6b1e5922106),(288,p 0x74b5ac7962108),(127,p 0x192d6b1e294a)] ?_
  decide +kernel

theorem step16339 : Forces 15 137 12 [1,7,6,0,0,0,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc58e62873125cb41caa278c41852082902),(454,p 0xe9cc58e62863125ca41c9a278c41852082902)] ?_
  decide +kernel

theorem step16340 : Forces 15 137 12 [1,7,6,0,0,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7343 : Forces 15 137 11 [1,7,6,0,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16335⟩, step16336⟩, step16337⟩, True.intro⟩, step16338⟩, True.intro⟩, True.intro⟩, step16339⟩, step16340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7344 : Forces 15 137 11 [1,7,6,0,0,0,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1d398b1cc5195ca41c9a278c41852082902),(834,p 0x1ac61544841c7962108)] ?_
  decide +kernel

theorem step7345 : Forces 15 137 11 [1,7,6,0,0,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3003 : Forces 15 137 10 [1,7,6,0,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7339⟩, step7340⟩, step7341⟩, True.intro⟩, step7342⟩, step7343⟩, True.intro⟩, step7344⟩, step7345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3004 : Forces 15 137 10 [1,7,6,0,0,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x3a73167595ca41c9a278c41852082902),(435,p 0x3a731665754941c89e58a41842082102),(434,p 0x3a73165d74c941c89e58a41842082102),(435,p 0x55321081e294a),(435,p 0x55321081a294a)] ?_
  decide +kernel

theorem step3005 : Forces 15 137 10 [1,7,6,0,0,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 11 14 14 ?_
  decide +kernel

theorem step1655 : Forces 15 137 9 [1,7,6,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2998⟩, step2999⟩, step3000⟩, True.intro⟩, step3001⟩, step3002⟩, step3003⟩, step3004⟩, step3005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1094 : Forces 15 137 8 [1,7,6,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1655
  decide +kernel

theorem step1095 : Forces 15 137 8 [1,0,6,7,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(84,p 0x75d75d5cb41caa639481ca31e3882),(243,p 0x75d75d5cb41caa639481ca31a3082),(48,p 0x75d7595ca41c9a2394818a3162882),(48,p 0x75d65754a41c9a2314814a3162882),(192,p 0x75d65754a41c8a2294814a3162882),(391,p 0x75d65754941c89e294814a3122082),(63,p 0xeaeaaa890838f14a50e1882),(288,p 0xeaeaa6890838f14a50e1882),(127,p 0xcaeaa6890838f14a50e1882)] ?_
  decide +kernel

theorem step1096 : Forces 15 137 8 [1,0,6,0,7,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(208,p 0x75d75d5cb41ca92628f1c831a3082),(104,p 0x75d75754a41c990628f1883162882),(521,p 0x75d75754a41c990628d1483162882),(209,p 0x75b5d54c941c78e628b10830e1882),(208,p 0x7595d54c941c78e628b10830e1882),(208,p 0x25290a1082)] ?_
  decide +kernel

theorem step1097 : Forces 15 137 8 [1,0,6,0,0,7,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(188,p 0x75d75d64b41c5a0c55120831e3882),(62,p 0x75d75d5cb41c520c4cf1c831a3082),(125,p 0x75d75954a41c4a0c44f1883162882),(31,p 0x75d5d754941c420c3cd1483122082),(94,p 0x75d5d754941c420c3cd1083122082),(31,p 0x75d5d74c941c420c3cd1083122082),(407,p 0x75d5d74c941c420c3cb1083122082),(124,p 0x7595d54c941c420c3c910830e1882),(563,p 0x3abaeaa2420e34910830e1882)] ?_
  decide +kernel

theorem step1098 : Forces 15 137 8 [1,0,6,0,0,0,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x75d7572d2816939544d1483162882),(953,p 0x75d5d5292812939144b1483122082)] ?_
  decide +kernel

theorem step1099 : Forces 15 137 8 [1,0,6,0,0,0,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x75d74e524b9683954cf1c831a3082),(58,p 0x75d74e524b9683954cf1c83162882),(230,p 0x75d74e524b9483934cf1c83162882),(574,p 0x75d5cb524a9283913cb1483122082),(345,p 0x75754a524990838f34910830e1882)] ?_
  decide +kernel

theorem step1100 : Forces 15 137 8 [1,0,6,0,0,0,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 10005 [(165,p 0x75d396a3ab9683954cf1c831a3082),(70,p 0x75d396a32b94839544f1883162882),(259,p 0x75d396a32b94839344f1883162882),(71,p 0x75d396a2eb94839344f1883162882),(259,p 0x75d396a2eb94839344d1483162882),(23,p 0x7572d6a2a990838f34910830e1882),(165,p 0x7572d6a2a890838f34910830e1882),(23,p 0x1d2d6b2a890838f34910830e1882),(165,p 0x1d2d6b2a890838f2c910830e1882),(212,p 0x74b5acaa2420e3cb10840e1882)] ?_
  decide +kernel

theorem step1101 : Forces 15 137 8 [1,0,6,0,0,0,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 10005 [(38,p 0x74e62cebab9683975511c831e3882),(639,p 0x74e62ceb2b94839344f1883162882),(75,p 0x74e62cbaea92839144b1083122082),(225,p 0x74e62cbaea9283913cb1083122082),(76,p 0x74e62cbae99283913cb1083122082),(75,p 0x74e62cbae99283913cb10830e1882),(75,p 0x74e62cbaa99283913cb10830e1882),(75,p 0x12948f14a50a1082),(38,p 0x25290a1082)] ?_
  decide +kernel

theorem step1102 : Forces 15 137 8 [1,0,6,0,0,0,4,0,0,0,0,7,3,2] [] Required := by
  refine priced 10002 [(203,p 0x3aebaa94839344f1483162882),(405,p 0x3aeaea94839344f1483162882),(203,p 0x3aeaea9483933cd1483122082),(135,p 0x3abaaa9283913cb1083122082),(338,p 0x3aaaa992838f3cb10830e1882),(67,p 0x2eaaa42103cb10840e1882),(676,p 0xaa6421034b10840a1082),(68,p 0x2a4a5234b10840a1082)] ?_
  decide +kernel

theorem step563 : Forces 15 137 7 [1,0,6,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1094⟩, True.intro⟩, step1095⟩, step1096⟩, step1097⟩, True.intro⟩, step1098⟩, step1099⟩, step1100⟩, step1101⟩, step1102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step564 : Forces 15 137 7 [1,0,0,6,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(242,p 0xebaeb2b9483954472906962882),(61,p 0xebaeb2b9483934472906962882),(242,p 0xebaeb2a9483933c72905962882),(81,p 0xebacaea9483933c72905962882),(243,p 0xebacaea9483933c72905922082),(141,p 0xebacaea9283913c72905922082),(41,p 0xebacaaa9283913c72905922082),(141,p 0xebabaaa9283913c62904922082),(40,p 0xeaeaaaa92838f2c52904922082),(677,p 0xa1082)] ?_
  decide +kernel

theorem step565 : Forces 15 137 7 [1,0,0,0,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(152,p 0xebaebab94839324c51e6962882),(151,p 0xebaeb2b94839324c51e6962882),(606,p 0xebaeaea94839320c51e5962882),(303,p 0xeb2baa992838f1cc51638e1882),(303,p 0x94a438a1082),(303,p 0x38a1082)] ?_
  decide +kernel

theorem step566 : Forces 15 137 7 [1,0,0,0,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(71,p 0xebaebab96838b418aa279e3882),(7,p 0xebaebab96838a4189a279e3882),(161,p 0xebaebab96838a41899e79e3882),(7,p 0xebaebab94838a41899e79e3882),(414,p 0xebaeaea94838941889e5922082),(233,p 0xebabaea92838841879a4922082),(181,p 0xebabae99283884187964922082),(91,p 0x75755544841c69248e1882),(97,p 0x75755544841c69238e1882),(91,p 0x75755544841c59238e1882)] ?_
  decide +kernel

theorem step567 : Forces 15 137 7 [1,0,0,0,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(20,p 0xebaeba725031272eaa27962882),(144,p 0xebaeae5a502d272a89e5962882),(457,p 0xebaeae525029272689e5962882),(144,p 0xebaeae525029272689a5962882),(211,p 0xebabaa52502927268965922082),(212,p 0xebabaa52502927227964922082),(109,p 0xeb2baa4a5025272269238e1882)] ?_
  decide +kernel

end Pure15L137
