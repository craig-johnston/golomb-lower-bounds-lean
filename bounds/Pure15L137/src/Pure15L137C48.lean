import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2054 : Forces 15 137 10 [1,3,0,0,7,0,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa990628f34518828c2),(2,p 0x75d2d6a2eaa688e628d24418820c2),(2,p 0x1d2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2055 : Forces 15 137 10 [1,3,9,0,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x3ae9cb5195d54c831478c41852082902),(1,p 0x318c2689e318c)] ?_
  decide +kernel

theorem step2056 : Forces 15 137 10 [1,3,0,9,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(49,p 0x3ae9cb5195d54c9314418834618830c2),(728,p 0x3ae9cb5195d54c8314398834518828c2),(48,p 0x3ae98b5175554c8314398834518828c2),(97,p 0x3ae98b5175554c831439882c518828c2),(49,p 0x3ae98b5175534c831439882c518828c2),(48,p 0xe98b5955533c631431882c418820c2),(49,p 0x398c2689e318c)] ?_
  decide +kernel

theorem step2057 : Forces 15 137 10 [1,3,0,0,7,9,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb51d65528e614729134618830c2),(111,p 0x3ae9cb51d5d528e612728f34618830c2),(111,p 0x3ae9cb5195d528e612728f34618830c2),(111,p 0x3ae9cb5195d524e610728f34618830c2),(334,p 0x3ae9cb5195d524e610728f34518828c2),(444,p 0x1d5cb5a8aa288e73091c318818c2),(334,p 0xc6304210)] ?_
  decide +kernel

theorem step4159 : Forces 15 137 11 [1,3,0,0,7,0,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9230 : Forces 15 137 12 [1,3,10,0,7,0,9,0,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step9231 : Forces 15 137 12 [1,3,10,11,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step9232 : Forces 15 137 12 [1,3,10,0,7,11,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(385,p 0xeba72d4657290714830941478c41862083102),(384,p 0xeba72d4657290712830841478c41852082902),(769,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step9233 : Forces 15 137 12 [1,3,10,0,7,0,9,11,0,5,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xeba72d464b4a0524e54931478c41862083102),(2,p 0xeba72d45cb4a0524e4c831468a41852082902),(1,p 0xeba72d45ca4a0524e44831468a41852082902),(3,p 0x18c6094a4318c)] ?_
  decide +kernel

theorem step9234 : Forces 15 137 12 [1,3,10,0,7,0,9,0,11,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xeba72d431692e520e4c831478c41852082902),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step9235 : Forces 15 137 12 [1,3,10,0,7,0,9,0,0,5,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step9236 : Forces 15 137 12 [1,3,10,0,7,0,9,0,0,5,0,11,6,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8caa520e44831468a41852082902),(434,p 0xb5acaa6420e3c63142908),(435,p 0xb5acaa2420e3c63142908),(435,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step4160 : Forces 15 137 11 [1,3,10,0,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9231⟩, True.intro⟩, step9232⟩, True.intro⟩, step9233⟩, step9234⟩, True.intro⟩, step9235⟩, step9236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4161 : Forces 15 137 11 [1,3,0,10,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step4162 : Forces 15 137 11 [1,3,0,0,7,10,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x1d74e5a8cae520e290612828f34618830c2),(625,p 0x1d74e5a8cae520e250610828f34518828c2),(417,p 0x7572d6a2a99083891c318818c2)] ?_
  decide +kernel

theorem step4163 : Forces 15 137 11 [1,3,0,0,7,0,9,10,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0x1d74e5a8c96940a49ca90628f34518828c2),(294,p 0x1d74e5a8b96940a49c990628f2c518828c2),(294,p 0x1d74e5a8b94940a49c990628d2c518828c2),(589,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9237 : Forces 15 137 12 [1,3,0,0,7,0,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9238 : Forces 15 137 12 [1,3,11,0,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step9239 : Forces 15 137 12 [1,3,0,11,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9240 : Forces 15 137 12 [1,3,0,0,7,11,9,0,10,5,0,0,6,2] [] Required := by
  refine priced 10004 [(155,p 0xeba72d439692e5a0e29061282913c718838c2),(388,p 0xeba72d439692e5a0e290612828f34618830c2),(155,p 0xeba72d439692e520e290612828f34618830c2),(310,p 0x74b5ac99083891c318818c2),(77,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step9241 : Forces 15 137 12 [1,3,0,0,7,0,9,11,10,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0990628f34518828c2),(1,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step9242 : Forces 15 137 12 [1,3,0,0,7,0,9,0,10,5,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cc58e628731264b41c992628f34618830c2)] ?_
  decide +kernel

theorem step9243 : Forces 15 137 12 [1,3,0,0,7,0,9,0,10,5,0,11,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step4164 : Forces 15 137 11 [1,3,0,0,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9238⟩, step9239⟩, True.intro⟩, step9240⟩, True.intro⟩, step9241⟩, True.intro⟩, True.intro⟩, step9242⟩, step9243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4165 : Forces 15 137 11 [1,3,0,0,7,0,9,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(62,p 0x1d398b1cc51d5cb41ca94628f3c718838c2),(247,p 0x1d398b1cc5195ca41c990628f34518828c2),(617,p 0x1d398b1cc5195ca41c990628f2c518828c2),(123,p 0xe98c59544841c78e62891c318818c2),(124,p 0x63184d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step4166 : Forces 15 137 11 [1,3,0,0,7,0,9,0,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb51954a41c990628f2c518828c2),(834,p 0xb96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2058 : Forces 15 137 10 [1,3,0,0,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4160⟩, step4161⟩, True.intro⟩, step4162⟩, True.intro⟩, step4163⟩, step4164⟩, True.intro⟩, step4165⟩, step4166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4167 : Forces 15 137 11 [1,3,0,0,7,0,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4168 : Forces 15 137 11 [1,3,10,0,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c831468c41852082902),(1,p 0x631825291e318c)] ?_
  decide +kernel

theorem step4169 : Forces 15 137 11 [1,3,0,10,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step4170 : Forces 15 137 11 [1,3,0,0,7,10,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x1d74e5a8c96941528e612728f34618830c2),(625,p 0x1d74e5a8c96941524e610728f34518828c2),(417,p 0xeae5ad45494a088e73091c318818c2)] ?_
  decide +kernel

theorem step4171 : Forces 15 137 11 [1,3,0,0,7,0,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0x1d74e5a8c96940a49ca90628f34518828c2),(294,p 0x1d74e5a8b96940a49c990628f2c518828c2),(294,p 0x1d74e5a8b94940a49c990628d2c518828c2),(589,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step4172 : Forces 15 137 11 [1,3,0,0,7,0,0,9,10,5,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4173 : Forces 15 137 11 [1,3,0,0,7,0,0,9,0,5,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9244 : Forces 15 137 12 [1,3,0,0,7,0,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9245 : Forces 15 137 12 [1,3,11,0,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a8b94941544831468a41852082902),(834,p 0x5cb5a8a9294113c63142908),(833,p 0x2d6b14948f3463142108)] ?_
  decide +kernel

theorem step9246 : Forces 15 137 12 [1,3,0,11,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step9247 : Forces 15 137 12 [1,3,0,0,7,11,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step9248 : Forces 15 137 12 [1,3,0,0,7,0,11,9,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(417,p 0x74e5a8c96940a49c990628f2c518828c2),(416,p 0x74e5a8b94940a49c990628f2c518828c2),(834,p 0x2e5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9249 : Forces 15 137 12 [1,3,0,0,7,0,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step9250 : Forces 15 137 12 [1,3,0,0,7,0,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 9 11 11 13 16 ?_
  decide +kernel

theorem step4174 : Forces 15 137 11 [1,3,0,0,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step9244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9245⟩, step9246⟩, True.intro⟩, step9247⟩, step9248⟩, True.intro⟩, step9249⟩, True.intro⟩, step9250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2059 : Forces 15 137 10 [1,3,0,0,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4168⟩, step4169⟩, True.intro⟩, step4170⟩, step4171⟩, True.intro⟩, step4172⟩, True.intro⟩, step4173⟩, step4174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2060 : Forces 15 137 10 [1,3,0,0,7,0,0,0,9,5,0,0,6,2] [] Required := by
  refine priced 5001 [(220,p 0x3ae9cb50e5a4baaa92628f34618830c2),(126,p 0x3ae9cb50c5a4baa990628d2c518828c2),(63,p 0x3ae98b50b5a4aaa88e628d2c518828c2),(94,p 0x1d5cb5a89a278c628b1c318818c2),(126,p 0x74b5ac9a268c628b1c318818c2)] ?_
  decide +kernel

theorem step2061 : Forces 15 137 10 [1,3,0,0,7,0,0,0,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(27,p 0x3a7316398a32baea90628f34518828c2),(782,p 0x3a7316398a32baa990628f34518828c2),(27,p 0x3a7316398a32baa990628d2c518828c2),(119,p 0x3a7316398a2ebaa88e628b24418820c2),(66,p 0x398c2e9a278c62891c318818c2),(53,p 0x398c2a9a278c62891c318818c2),(67,p 0xd630aa288e63091c318818c2),(13,p 0xc6309a288e63091c318818c2),(66,p 0xc6309a278e63091c318818c2),(53,p 0x89e318c1c318818c2)] ?_
  decide +kernel

theorem step4175 : Forces 15 137 11 [1,3,0,0,7,0,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4176 : Forces 15 137 11 [1,3,10,0,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine priced 10004 [(652,p 0xe9cb5195d54c831478c41852082902),(218,p 0xe9cb51955544731468a41852082902),(652,p 0x16b59544f3c63142108),(217,p 0x5513c63182108)] ?_
  decide +kernel

theorem step4177 : Forces 15 137 11 [1,3,0,10,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step4178 : Forces 15 137 11 [1,3,0,0,7,10,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step4179 : Forces 15 137 11 [1,3,0,0,7,0,10,0,0,5,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb51954a41c990628f2c518828c2),(834,p 0xb96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9251 : Forces 15 137 12 [1,3,0,0,7,0,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9252 : Forces 15 137 12 [1,3,11,0,7,0,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9253 : Forces 15 137 12 [1,3,0,11,7,0,0,10,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18133 : Forces 15 137 13 [1,3,0,0,7,11,0,10,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18134 : Forces 15 137 13 [1,3,12,0,7,11,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18135 : Forces 15 137 13 [1,3,0,12,7,11,0,10,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28819 : Forces 15 137 14 [1,3,0,0,7,11,12,10,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28820 : Forces 15 137 14 [1,3,13,0,7,11,12,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28821 : Forces 15 137 14 [1,3,0,13,7,11,12,10,0,5,0,9,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28822 : Forces 15 137 14 [1,3,0,0,7,11,12,10,13,5,0,9,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step28823 : Forces 15 137 14 [1,3,0,0,7,11,12,10,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 10 14 30 ?_
  decide +kernel

theorem step18136 : Forces 15 137 13 [1,3,0,0,7,11,12,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step28819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28820⟩, step28821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28822⟩, True.intro⟩, step28823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18137 : Forces 15 137 13 [1,3,0,0,7,11,0,10,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18138 : Forces 15 137 13 [1,3,0,0,7,11,0,10,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9254 : Forces 15 137 12 [1,3,0,0,7,11,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18134⟩, step18135⟩, True.intro⟩, True.intro⟩, step18136⟩, True.intro⟩, step18137⟩, True.intro⟩, step18138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9255 : Forces 15 137 12 [1,3,0,0,7,0,11,10,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(417,p 0x74e5a8c96940a49c990628f2c518828c2),(416,p 0x74e5a8b94940a49c990628f2c518828c2),(834,p 0x2e5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9256 : Forces 15 137 12 [1,3,0,0,7,0,0,10,11,5,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x74e5a862d22d682a990628f34518828c2),(1,p 0x172d6a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step9257 : Forces 15 137 12 [1,3,0,0,7,0,0,10,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4180 : Forces 15 137 11 [1,3,0,0,7,0,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step9251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9252⟩, step9253⟩, True.intro⟩, step9254⟩, step9255⟩, True.intro⟩, step9256⟩, True.intro⟩, step9257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4181 : Forces 15 137 11 [1,3,0,0,7,0,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4182 : Forces 15 137 11 [1,3,0,0,7,0,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 9 11 11 13 15 ?_
  decide +kernel

theorem step2062 : Forces 15 137 10 [1,3,0,0,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step4175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4176⟩, step4177⟩, True.intro⟩, step4178⟩, step4179⟩, step4180⟩, step4181⟩, True.intro⟩, step4182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1384 : Forces 15 137 9 [1,3,0,0,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step2054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2055⟩, step2056⟩, True.intro⟩, step2057⟩, step2058⟩, step2059⟩, step2060⟩, True.intro⟩, step2061⟩, step2062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step843 : Forces 15 137 8 [1,3,0,0,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1384
  decide +kernel

end Pure15L137
