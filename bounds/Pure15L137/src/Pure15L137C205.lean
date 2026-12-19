import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6162 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14257 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step14258 : Forces 15 137 12 [1,3,10,11,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step14259 : Forces 15 137 12 [1,3,10,0,8,11,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step25426 : Forces 15 137 13 [1,3,10,0,8,0,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25427 : Forces 15 137 13 [1,3,10,12,8,0,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25428 : Forces 15 137 13 [1,3,10,0,8,12,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step39956 : Forces 15 137 16 [1,3,10,0,8,0,9,11,12,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39957 : Forces 15 137 16 [1,3,10,15,8,0,9,11,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step39958 : Forces 15 137 16 [1,3,10,0,8,15,9,11,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39959 : Forces 15 137 16 [1,3,10,0,8,0,9,11,12,6,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step39960 : Forces 15 137 16 [1,3,10,0,8,0,9,11,12,6,0,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step37588 : Forces 15 137 15 [1,3,10,0,8,0,9,11,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step39956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39957⟩, True.intro⟩, step39958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39959⟩, step39960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33283 : Forces 15 137 14 [1,3,10,0,8,0,9,11,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37588
  decide +kernel

theorem step25429 : Forces 15 137 13 [1,3,10,0,8,0,9,11,12,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step33283
  decide +kernel

theorem step25430 : Forces 15 137 13 [1,3,10,0,8,0,9,11,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731464b4a0524e4c831478c41852082902),(434,p 0x398c2a4a503c63142108)] ?_
  decide +kernel

theorem step25431 : Forces 15 137 13 [1,3,10,0,8,0,9,11,0,6,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45ca4a0524e44831468a41852082902),(1,p 0x2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step14260 : Forces 15 137 12 [1,3,10,0,8,0,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25427⟩, True.intro⟩, step25428⟩, True.intro⟩, True.intro⟩, step25429⟩, True.intro⟩, step25430⟩, step25431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25432 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step25433 : Forces 15 137 13 [1,3,10,12,8,0,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step25434 : Forces 15 137 13 [1,3,10,0,8,12,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step39961 : Forces 15 137 16 [1,3,10,0,8,0,9,12,11,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step39962 : Forces 15 137 16 [1,3,10,15,8,0,9,12,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step39963 : Forces 15 137 16 [1,3,10,0,8,15,9,12,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39964 : Forces 15 137 16 [1,3,10,0,8,0,9,12,11,6,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step41623 : Forces 15 137 17 [1,3,10,0,8,0,9,12,11,6,0,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c831478c41852082902),(2,p 0x74b5a85ad244731468841842082102),(2,p 0x5ad63c63142108)] ?_
  decide +kernel

theorem step41624 : Forces 15 137 17 [1,3,10,16,8,0,9,12,11,6,0,15,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step42538 : Forces 15 137 19 [1,3,10,0,8,16,9,12,11,6,0,15,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a078c41852082902),(2,p 0xe96b50b5a468841842082102),(2,p 0xb5ac2108)] ?_
  decide +kernel

theorem step42539 : Forces 15 137 19 [1,3,10,18,8,16,9,12,11,6,0,15,5,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step42540 : Forces 15 137 19 [1,3,10,0,8,16,9,12,11,6,18,15,5,2] [] Required := by
  refine collision 6 10 10 13 38 ?_
  decide +kernel

theorem step42383 : Forces 15 137 18 [1,3,10,0,8,16,9,12,11,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step42538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41625 : Forces 15 137 17 [1,3,10,0,8,16,9,12,11,6,0,15,5,2] [] Required := by
  refine advance 8 10 ?_ step42383
  decide +kernel

theorem step41626 : Forces 15 137 17 [1,3,10,0,8,0,9,12,11,6,16,15,5,2] [] Required := by
  refine collision 9 11 11 14 22 ?_
  decide +kernel

theorem step39965 : Forces 15 137 16 [1,3,10,0,8,0,9,12,11,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step41623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41624⟩, True.intro⟩, step41625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37589 : Forces 15 137 15 [1,3,10,0,8,0,9,12,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step39961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39962⟩, True.intro⟩, step39963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39964⟩, step39965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33284 : Forces 15 137 14 [1,3,10,0,8,0,9,12,11,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37589
  decide +kernel

theorem step25435 : Forces 15 137 13 [1,3,10,0,8,0,9,12,11,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step33284
  decide +kernel

theorem step25436 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,6,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step25437 : Forces 15 137 13 [1,3,10,0,8,0,9,0,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14261 : Forces 15 137 12 [1,3,10,0,8,0,9,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25433⟩, True.intro⟩, step25434⟩, True.intro⟩, step25435⟩, True.intro⟩, True.intro⟩, step25436⟩, step25437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14262 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step14263 : Forces 15 137 12 [1,3,10,0,8,0,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa520e44731468a41852082902),(477,p 0xb5acaa6420e3c63142108),(952,p 0x2d6b2a42103c63142108)] ?_
  decide +kernel

theorem step6163 : Forces 15 137 11 [1,3,10,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14258⟩, True.intro⟩, step14259⟩, True.intro⟩, step14260⟩, step14261⟩, True.intro⟩, step14262⟩, step14263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6164 : Forces 15 137 11 [1,3,0,10,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step14264 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14265 : Forces 15 137 12 [1,3,11,0,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14266 : Forces 15 137 12 [1,3,0,11,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step14267 : Forces 15 137 12 [1,3,0,0,8,10,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 73 [(1,p 0xeba72d474c4a05a4e29261492913c618830c2),(1,p 0xeba72d474b4a05a4e292614929134618830c2),(4,p 0x75d396a2e5250292712930f2c518828c2),(4,p 0x7572d6a1494891c318818c2)] ?_
  decide +kernel

theorem step14268 : Forces 15 137 12 [1,3,0,0,8,10,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14269 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e250610828f34518828c2),(434,p 0x398c2a99083891c318818c2)] ?_
  decide +kernel

theorem step14270 : Forces 15 137 12 [1,3,0,0,8,10,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6165 : Forces 15 137 11 [1,3,0,0,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14265⟩, step14266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14267⟩, step14268⟩, True.intro⟩, step14269⟩, step14270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14271 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25438 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25439 : Forces 15 137 13 [1,3,11,12,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step25440 : Forces 15 137 13 [1,3,11,0,8,12,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step33285 : Forces 15 137 14 [1,3,11,0,8,0,9,10,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step33286 : Forces 15 137 14 [1,3,11,13,8,0,9,10,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step33287 : Forces 15 137 14 [1,3,11,0,8,13,9,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step33288 : Forces 15 137 14 [1,3,11,0,8,0,9,10,12,6,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step33289 : Forces 15 137 14 [1,3,11,0,8,0,9,10,12,6,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step25441 : Forces 15 137 13 [1,3,11,0,8,0,9,10,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33286⟩, True.intro⟩, step33287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33288⟩, step33289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25442 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731464b4a0524e4c831478c41852082902),(434,p 0x398c2a4a503c63142108)] ?_
  decide +kernel

theorem step25443 : Forces 15 137 13 [1,3,11,0,8,0,9,10,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14272 : Forces 15 137 12 [1,3,11,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25439⟩, True.intro⟩, step25440⟩, True.intro⟩, True.intro⟩, step25441⟩, True.intro⟩, step25442⟩, step25443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14273 : Forces 15 137 12 [1,3,0,11,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step14274 : Forces 15 137 12 [1,3,0,0,8,11,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14275 : Forces 15 137 12 [1,3,0,0,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a16b48b5a0990628f2c518828c2),(834,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14276 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96940a49c990628f34518828c2),(434,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25444 : Forces 15 137 13 [1,3,0,0,8,0,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25445 : Forces 15 137 13 [1,3,12,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25446 : Forces 15 137 13 [1,3,0,12,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step33290 : Forces 15 137 14 [1,3,0,0,8,12,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33291 : Forces 15 137 14 [1,3,13,0,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33292 : Forces 15 137 14 [1,3,0,13,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33293 : Forces 15 137 14 [1,3,0,0,8,12,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33294 : Forces 15 137 14 [1,3,0,0,8,12,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25447 : Forces 15 137 13 [1,3,0,0,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33291⟩, step33292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33293⟩, True.intro⟩, step33294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25448 : Forces 15 137 13 [1,3,0,0,8,0,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25449 : Forces 15 137 13 [1,3,0,0,8,0,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14277 : Forces 15 137 12 [1,3,0,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25445⟩, step25446⟩, True.intro⟩, step25447⟩, True.intro⟩, True.intro⟩, step25448⟩, True.intro⟩, step25449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6166 : Forces 15 137 11 [1,3,0,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14272⟩, step14273⟩, True.intro⟩, step14274⟩, True.intro⟩, True.intro⟩, step14275⟩, True.intro⟩, step14276⟩, step14277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14278 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25450 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step25451 : Forces 15 137 13 [1,3,11,12,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step25452 : Forces 15 137 13 [1,3,11,0,8,12,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step33295 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step33296 : Forces 15 137 14 [1,3,11,13,8,0,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step33297 : Forces 15 137 14 [1,3,11,0,8,13,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step33298 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,6,13,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step33299 : Forces 15 137 14 [1,3,11,0,8,0,9,12,10,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step25453 : Forces 15 137 13 [1,3,11,0,8,0,9,12,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33296⟩, True.intro⟩, step33297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33298⟩, step33299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25454 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,6,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step25455 : Forces 15 137 13 [1,3,11,0,8,0,9,0,10,6,0,12,5,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e44831468a41852082902),(455,p 0x2d6b26420e3c63142108),(454,p 0xb5ac42103c63142108),(909,p 0x1084063182108)] ?_
  decide +kernel

theorem step14279 : Forces 15 137 12 [1,3,11,0,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25451⟩, True.intro⟩, step25452⟩, True.intro⟩, step25453⟩, True.intro⟩, True.intro⟩, step25454⟩, step25455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14280 : Forces 15 137 12 [1,3,0,11,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xeba72d439692e5a0e549314418834618830c2),(151,p 0xeba72d431692e520e4c831439882c518828c2),(303,p 0xeba72d431692a520e4c831439882c518828c2),(455,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step14281 : Forces 15 137 12 [1,3,0,0,8,11,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step25456 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step25457 : Forces 15 137 13 [1,3,12,0,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25458 : Forces 15 137 13 [1,3,0,12,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25459 : Forces 15 137 13 [1,3,0,0,8,12,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step25460 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,6,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624990628f34518828c2),(2,p 0x74e62c88e628d24418820c2),(2,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step25461 : Forces 15 137 13 [1,3,0,0,8,0,9,11,10,6,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step14282 : Forces 15 137 12 [1,3,0,0,8,0,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25457⟩, step25458⟩, True.intro⟩, step25459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25460⟩, step25461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14283 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step14284 : Forces 15 137 12 [1,3,0,0,8,0,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6167 : Forces 15 137 11 [1,3,0,0,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14279⟩, step14280⟩, True.intro⟩, step14281⟩, True.intro⟩, step14282⟩, True.intro⟩, True.intro⟩, step14283⟩, step14284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6168 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14285 : Forces 15 137 12 [1,3,0,0,8,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14286 : Forces 15 137 12 [1,3,11,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14287 : Forces 15 137 12 [1,3,0,11,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8cae520e4c8314398834518828c2),(1,p 0x74e5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step25462 : Forces 15 137 13 [1,3,0,0,8,11,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25463 : Forces 15 137 13 [1,3,12,0,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25464 : Forces 15 137 13 [1,3,0,12,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step33300 : Forces 15 137 14 [1,3,0,0,8,11,9,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33301 : Forces 15 137 14 [1,3,13,0,8,11,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33302 : Forces 15 137 14 [1,3,0,13,8,11,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33303 : Forces 15 137 14 [1,3,0,0,8,11,9,12,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33304 : Forces 15 137 14 [1,3,0,0,8,11,9,12,0,6,13,10,5,2] [] Required := by
  refine collision 4 7 10 13 28 ?_
  decide +kernel

theorem step25465 : Forces 15 137 13 [1,3,0,0,8,11,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33301⟩, step33302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33303⟩, True.intro⟩, step33304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25466 : Forces 15 137 13 [1,3,0,0,8,11,9,0,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step25467 : Forces 15 137 13 [1,3,0,0,8,11,9,0,0,6,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step14288 : Forces 15 137 12 [1,3,0,0,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25463⟩, step25464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25465⟩, step25466⟩, True.intro⟩, step25467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25468 : Forces 15 137 13 [1,3,0,0,8,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25469 : Forces 15 137 13 [1,3,12,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25470 : Forces 15 137 13 [1,3,0,12,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25471 : Forces 15 137 13 [1,3,0,0,8,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25472 : Forces 15 137 13 [1,3,0,0,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25473 : Forces 15 137 13 [1,3,0,0,8,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14289 : Forces 15 137 12 [1,3,0,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25469⟩, step25470⟩, True.intro⟩, step25471⟩, True.intro⟩, True.intro⟩, step25472⟩, True.intro⟩, step25473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14290 : Forces 15 137 12 [1,3,0,0,8,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14291 : Forces 15 137 12 [1,3,0,0,8,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6169 : Forces 15 137 11 [1,3,0,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14286⟩, step14287⟩, True.intro⟩, step14288⟩, True.intro⟩, step14289⟩, step14290⟩, True.intro⟩, step14291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2584 : Forces 15 137 10 [1,3,0,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6163⟩, step6164⟩, True.intro⟩, step6165⟩, True.intro⟩, step6166⟩, step6167⟩, True.intro⟩, step6168⟩, step6169⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
